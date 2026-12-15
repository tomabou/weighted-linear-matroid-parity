import WordBootReloc
import WordBootSearch

/-! Fixed block for one old ordinary pivot opcode, and a fixed block for
one of the two signed primary comparisons. There is no Real-RAM opcode. -/
namespace WordBootPivotBlock
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordBootAuxCPU (atPC inst jumpAt)
open WordBootReloc (place translate taken branchTarget retag)
open WordBootGate (save captureAt captured priceAt ownEnv sameEnv)
open WordBootPrimaryCPU (diff diff_eval)

def ordinaryCode (a : Nat→Nat) (q : Nat) (op : Inst) : List Code :=
  let p := a q
  [.ordinary (translate (p+2) op), .ordinary (.jump (a (q+1))),
   .ordinary (.jump (a ((branchTarget op).getD (q+1)))),
   .ordinary .abort,.ordinary .abort,.ordinary .abort]

structure OrdinaryBlock (pr : List Code) (a : Nat→Nat) (q : Nat) (op : Inst) : Prop where
  point : ∀ j<3, pr.getD (a q+j) (.ordinary .abort) = (ordinaryCode a q op).getD j (.ordinary .abort)

def priceCode (_p lhs rhs yes no : Nat) : List Code :=
  [.capture .labels (.reg lhs), .capture .width (.reg rhs),
   .compute false .old (WordBootGate.price .labels), .compute false .seen (WordBootGate.price .width),
   .branch (diff .old .seen) .zero yes, .ordinary (.jump no)]

structure PriceBlock (pr : List Code) (p lhs rhs yes no : Nat) : Prop where
  point : ∀ j<6, pr.getD (p+j) (.ordinary .abort) = (priceCode p lhs rhs yes no).getD j (.ordinary .abort)

variable {b f : Nat} {F P : Type} [Lean.Grind.Field F] [DecidableEq F]
  [IntModule P] [LE P] [DecidableLE P] {C : Codec F f} {u : Input F P} {sc : Scalars P}
  {x y : Ctrl F P} {a : Nat→Nat} {op : Inst} {pr : List Code}
  {σ : State b f} {H : File b} {I : InputROM b f}

theorem ordinary (block : OrdinaryBlock pr a x.pc op) (room : Small b (a x.pc+2))
    (size : Size b u x) (roomF : Small b (x.pc+1))
    (roomOp : Small b (Address.span op)) (plain : Address.price op=false)
    {weights : Ix b → Word b} (act : ParityCode.decode sc u x op = .step y) :
    Run C ⟨image b C u,weights⟩ pr (place a C x H) (.step (place a C y H)) 2 := by
  let p := a x.pc
  let σx := lower b C x
  let σy := lower b C y
  let flag := taken C σx op
  have old := simulate sc C size op (Address.ok op roomOp plain)
  rw [act] at old
  change dispatch C (image b C u) σx op = .step σy at old
  have e := WordBootReloc.jump_dispatch (C:=C) (I:=⟨image b C u,weights⟩) (v:=σx)
    (room.down (by omega : p≤p+2)) plain
  rw [old] at e
  have s := inst (C:=C) (I:=⟨image b C u,weights⟩) (σ:=σx) (H:=H)
    (room.down (by omega : p≤p+2)) (block.point 0 (by decide)) e
  have srcPc := WordBootReloc.original_pc (C:=C) size roomOp act plain roomF
  change y.pc = if flag then (branchTarget op).getD (x.pc+1) else x.pc+1 at srcPc
  change Run C ⟨image b C u,weights⟩ pr (atPC σx H p) (.step (atPC σy H (a y.pc))) 2
  by_cases yes : flag=true
  · rw [ite_eq_left yes] at srcPc
    have r : Out.step (atPC σy H (p+2)) =
        lift H (retag (if taken C σx op then p+2 else p+1) (.step σy)) := by
      simp only [show taken C σx op=true from yes,ite_eq_left,retag,lift,atPC]
    rw [←r] at s
    exact .more s (.one (jumpAt room (by rw [srcPc]; exact block.point 2 (by decide))))
  · rw [ite_eq_right yes] at srcPc
    have r : Out.step (atPC σy H (p+1)) =
        lift H (retag (if taken C σx op then p+2 else p+1) (.step σy)) := by
      simp only [show ¬(taken C σx op=true) from yes,Bool.false_eq_true,ite_false,retag,lift,atPC]
    rw [←r] at s
    exact .more s (.one (jumpAt (room.down (by omega)) (by rw [srcPc]; exact block.point 1 (by decide))))

theorem compareAt {pc yes : Nat} {e : Expr} {z : Int} (room : Small b pc)
    (entry : pr.getD pc (.ordinary .abort)=.branch e .zero yes)
    (value : Eval H.main H.env e z 5) :
    Tick C I pr (atPC σ H pc) (.step (atPC σ H (if z≤0 then yes else pc+1))) 10 := by
  have t : Tick C I pr (atPC σ H pc) (chosen (go σ pc) H z 0 yes) 10 := by
    unfold Tick Native.fetch atPC
    change Do C I (go σ pc) H (pr.getD (idx b pc).val _) _ _
    rw [idx_eq room,entry]
    exact .branch value zero_read
  have e : chosen (go σ pc) H z 0 yes =
      .step (atPC σ H (if z≤0 then yes else pc+1)) := by
    have d : z<0 ∨ (z=0 ∧ (0:Int)≤0) ↔ z≤0 := by omega
    simp only [chosen,atPC,next,go,idx_eq room,d]
    split <;> rfl
  rwa [e] at t

theorem primary {p lhs rhs yes no : Nat} (block : PriceBlock pr p lhs rhs yes no)
    (room : Small b (p+5)) {j k : Nat}
    (first : labelAt σ (.reg lhs)=j) (second : labelAt σ (.reg rhs)=k)
    (neg : (H.env .scale).val=(-1))
    (fit : Fits b (get H.main .digit j 0 0-get H.main .digit k 0 0)) :
    ∃ G q, Run C I pr (atPC σ H p)
      (.step (atPC σ G (if get H.main .digit j 0 0≤get H.main .digit k 0 0 then yes else no))) q ∧
      q≤29 ∧ G.main=H.main ∧ G.aux=H.aux ∧ (G.env .scale).val=(H.env .scale).val ∧
      (G.env .outer).val=(H.env .outer).val := by
  let A := save H .labels j
  let B := save A .width k
  let a := get H.main .digit j 0 0
  let b' := get H.main .digit k 0 0
  let D := save B .old a
  let G := save D .seen b'
  have jp := captured σ (.reg lhs)
  rw [first] at jp
  have kp := captured σ (.reg rhs)
  rw [second] at kp
  have ra (i : Nat) (hi : i≤5) := room.down (show p+i≤p+5 by omega)
  have t0 := captureAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.labels) (a:=.reg lhs)
    (ra 0 (by decide)) (block.point 0 (by decide))
  rw [first] at t0
  have t1 := captureAt (C:=C) (I:=I) (σ:=σ) (H:=A) (dst:=.width) (a:=.reg rhs)
    (ra 1 (by decide)) (block.point 1 (by decide))
  rw [second] at t1
  have jb : atReg B.env .labels j :=
    (sameEnv A (by decide : Reg.labels ≠ .width) k).trans (ownEnv H .labels jp)
  have kd : atReg D.env .width k :=
    (sameEnv B (by decide : Reg.width ≠ .old) a).trans (ownEnv A .width kp)
  have t2 := priceAt (C:=C) (I:=I) (σ:=σ) (H:=B) (dst:=.old) (r:=.labels)
    (ra 2 (by decide)) (block.point 2 (by decide)) jb
  have t3 := priceAt (C:=C) (I:=I) (σ:=σ) (H:=D) (dst:=.seen) (r:=.width)
    (ra 3 (by decide)) (block.point 3 (by decide)) kd
  have sa : Fits b a := (H.main .digit (idx b j) (idx b 0) (idx b 0)).property
  have sb : Fits b b' := (H.main .digit (idx b k) (idx b 0) (idx b 0)).property
  have va : (G.env .old).val=a :=
    (sameEnv D (by decide : Reg.old ≠ .seen) b').trans (ownEnv B .old sa)
  have vb : (G.env .seen).val=b' := ownEnv D .seen sb
  have neg' : (G.env .scale).val=(H.env .scale).val := by
    unfold G D B A
    simp only [sameEnv _ (by decide : Reg.scale ≠ .seen),sameEnv _ (by decide : Reg.scale ≠ .old),
      sameEnv _ (by decide : Reg.scale ≠ .width),sameEnv _ (by decide : Reg.scale ≠ .labels)]
  have outer' : (G.env .outer).val=(H.env .outer).val := by
    unfold G D B A
    simp only [sameEnv _ (by decide : Reg.outer ≠ .seen),sameEnv _ (by decide : Reg.outer ≠ .old),
      sameEnv _ (by decide : Reg.outer ≠ .width),sameEnv _ (by decide : Reg.outer ≠ .labels)]
  have ev := diff_eval G.main G.env .old .seen (neg'.trans neg) (by rw [va,vb]; exact fit)
  rw [va,vb] at ev
  have t4 := compareAt (C:=C) (I:=I) (σ:=σ) (H:=G) (ra 4 (by decide))
    (block.point 4 (by decide)) ev
  change Tick C I pr (atPC σ A (p+1)) (.step (atPC σ B (p+2))) 3 at t1
  change Tick C I pr (atPC σ B (p+2)) (.step (atPC σ D (p+3))) 6 at t2
  change Tick C I pr (atPC σ D (p+3)) (.step (atPC σ G (p+4))) 6 at t3
  change Tick C I pr (atPC σ H p) (.step (atPC σ A (p+1))) 3 at t0
  by_cases hit : a≤b'
  · rw [ite_eq_left (by omega : a-b'≤0)] at t4
    change ∃ G q, Run C I pr (atPC σ H p) (.step (atPC σ G (if a≤b' then yes else no))) q ∧ _
    rw [ite_eq_left hit]
    exact ⟨G,28,.more t0 (.more t1 (.more t2 (.more t3 (.one t4)))),by decide,rfl,rfl,neg',outer'⟩
  · rw [ite_eq_right (by omega : ¬a-b'≤0)] at t4
    have t5 := jumpAt (C:=C) (I:=I) (σ:=σ) (H:=G) room (block.point 5 (by decide))
    change ∃ G q, Run C I pr (atPC σ H p) (.step (atPC σ G (if a≤b' then yes else no))) q ∧ _
    rw [ite_eq_right hit]
    exact ⟨G,29,.more t0 (.more t1 (.more t2 (.more t3 (.more t4 (.one t5))))),by decide,rfl,rfl,neg',outer'⟩

#print axioms primary
#print axioms ordinary
#print axioms compareAt
end WordBootPivotBlock
