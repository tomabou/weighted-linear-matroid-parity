import WordBasisLaunch
/-! Shift-free native bootstrap: use the preceding ceiling and width
registers, not caller-supplied dimensions or an indirect high-row table. -/
namespace WordRAM.Native.Launch
open Ordinary ParityCode PortController WordBootWeightSpec
open ParityPriceDigits (count)
open WordBootAuxCPU (atPC)
open WordBootGate (save sameEnv ownEnv)
open WordBootWeightAbs (compAt)
open WordBootWeightInit (litAt)
open WordAudit (blockCount blockWidth)
open Basis (Plan array mainStore away Initialized initFee primaryFee)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] {u : Input F P} {L : Nat→Int}
  {b f r w m i j n K s : Nat}
  {H T : File b} {σ : State b f} {C : Codec F f} {I : InputROM b f} {code : List Code}

def mode : Expr := .add (.reg .seen) (.mul (.reg .scale) (.reg .scale))
def size : Expr := .add (.reg .labels) (.reg .terms)
def finish : List Code :=
  [.compute false .outer mode,.lit .seen 1,.compute false .terms size,
   .compute false .labels Basis.countExpr,.execute false Basis.primary,.execute true Basis.init]

theorem prime (front tail : List Code) (pc : Small b (front.length+3))
    (p : Ready u L H T r w) (room : Small b (r*w+1+grand u)) :
    ∃D, Run C I (front++finish++tail) (atPC σ T front.length)
      (.step (atPC σ D (front.length+4))) 18 ∧
      D.main=T.main ∧ D.aux=T.aux ∧ Plan D.env (r*w+1+grand u) r w ∧
      atReg D.env .outer (r*w+1 : Nat) ∧ atReg D.env .terms (grand u) := by
  let s := r*w+1
  let A := save T .outer s
  let B := save A .seen 1
  let E := save B .terms (grand u)
  let D := save E .labels (s+grand u : Nat)
  have ent (i : Nat) (hi : i<4) := WordBootCell.embedded front finish tail i (show i<6 by omega)
  have ok (i : Nat) (hi : i<4) := pc.down (show front.length+i≤front.length+3 by omega)
  have one : Fits b 1 := room.down (by change 1≤r*w+1+grand u;omega)
  have ss : Fits b s := nat_fits (room.down (Nat.le_add_right _ _))
  have sn : Fits b (grand u) := nat_fits (room.down (Nat.le_add_left _ _))
  have e0 : Eval T.main T.env mode s 5 := by
    change Eval _ _ _ ((r*w+1 : Nat):Int) _
    rw [Int.natCast_add]
    exact .add (var_read p.full) (.mul (var_read p.neg) (var_read p.neg) one)
      (by change Fits b (↑(r*w)+(↑(1:Nat):Int));rw [←Int.natCast_add];exact ss)
  have t0 := compAt (C:=C) (I:=I) (σ:=σ) (H:=T) (r:=.outer)
    (ok 0 (by decide)) (ent 0 (by decide)) e0 ss
  have t1 := litAt (C:=C) (I:=I) (σ:=σ) (H:=A) (dst:=.seen)
    (ok 1 (by decide)) (ent 1 (by decide)) one
  have pair (q : Reg) (a : q≠.seen) (b : q≠.outer) :
      (B.env q).val=(T.env q).val := (sameEnv A a _).trans (sameEnv T b _)
  have e2 : Eval B.main B.env size (grand u) 3 := by
    rw [grand,Int.natCast_add]
    exact .add (var_read ((pair .labels (by decide) (by decide)).trans p.pad))
      (var_read ((pair .terms (by decide) (by decide)).trans p.num))
      (by rw [←Int.natCast_add];exact sn)
  have t2 := compAt (C:=C) (I:=I) (σ:=σ) (H:=B) (r:=.terms)
    (ok 2 (by decide)) (ent 2 (by decide)) e2 sn
  have num : atReg E.env .terms (grand u) := ownEnv B .terms sn
  have out : atReg E.env .outer s := (sameEnv B (by decide : Reg.outer ≠ .terms) _).trans
    ((sameEnv A (by decide : Reg.outer ≠ .seen) _).trans (ownEnv T .outer ss))
  have e3 : Eval E.main E.env Basis.countExpr (s+grand u : Nat) 3 := by
    rw [Int.natCast_add]
    exact .add (var_read out) (var_read num) (by rw [←Int.natCast_add];exact nat_fits room)
  have t3 := compAt (C:=C) (I:=I) (σ:=σ) (H:=E) (r:=.labels)
    pc (ent 3 (by decide)) e3 (nat_fits room)
  have old (q : Reg) (a : q≠.labels) (b : q≠.terms) :
      (D.env q).val=(B.env q).val := (sameEnv E a _).trans (sameEnv B b _)
  have freeze (q : Reg) (a : q≠.labels) (b : q≠.terms) (c : q≠.seen) (d : q≠.outer) :
      (D.env q).val=(T.env q).val := (old q a b).trans (pair q c d)
  refine ⟨D,.more t0 (.more t1 (.more t2 (.one t3))),rfl,rfl,⟨?_,?_,?_,?_,?_,Nat.le_add_right _ _⟩,?_,?_⟩
  · exact (freeze .blocks (by decide) (by decide) (by decide) (by decide)).trans p.rows
  · exact (freeze .width (by decide) (by decide) (by decide) (by decide)).trans p.wide
  · exact ownEnv E .labels (nat_fits room)
  · exact (old .seen (by decide) (by decide)).trans (ownEnv A .seen one)
  · exact (freeze .scale (by decide) (by decide) (by decide) (by decide)).trans p.neg
  · exact (sameEnv E (by decide : Reg.outer ≠ .labels) _).trans out
  exact (sameEnv E (by decide : Reg.terms ≠ .labels) _).trans num

def panel (u : Input F P) (L : Nat→Int) (r w : Nat) :=
  mainStore (r*w+1) (fun j=>if j<grand u then ext u L j else 0)

structure Seeded (u : Input F P) (L : Nat→Int) (A B : File b) (r w K : Nat) : Prop where
  table : TripleTable B (array r w) (panel u L r w) (r*w+1+grand u) r w K
  fit : Plan B.env (r*w+1+grand u) r w
  out : atReg B.env .outer (r*w+1 : Nat)
  number : atReg B.env .terms (grand u)
  keep : B.main .gram=A.main .gram
  filled : Initialized A.aux B.aux (r*w+1+grand u) r w

def setupFee (r w n : Nat) := 20+primaryFee (r*w+1) n+initFee r (r*w+1+n) w

theorem bank {g h : Mem b} (same : ∀p i j, Small b p → Small b i → Small b j →
    get g .gram p i j=get h .gram p i j) : g .gram=h .gram := by
  funext p i j
  have e := same p i j p.isLt i.isLt j.isLt
  unfold get at e
  rw [show idx b p.val=p from Fin.ext (idx_eq p.isLt), show idx b i.val=i from Fin.ext (idx_eq i.isLt),
    show idx b j.val=j from Fin.ext (idx_eq j.isLt)] at e
  exact Subtype.ext e

theorem install (front tail : List Code) (pc : Small b (front.length+5))
    (p : Ready u L H T r w) (room : Small b (r*w+1+grand u))
    (bound : ∀j,(ext u L j).natAbs≤K) :
    ∃D, Run C I (front++finish++tail) (atPC σ T front.length)
      (.step (atPC σ D (front.length+6))) (setupFee r w (grand u)) ∧
      Seeded u L H D r w K := by
  obtain ⟨D,k,hm,ha,plan,out,num⟩ := prime (C:=C) (I:=I) (σ:=σ) front tail (pc.down (by omega)) p room
  obtain ⟨x,e,free,main⟩ := Basis.primary_ok num out room (by omega) p.extData.data
  obtain ⟨y,d,aux⟩ := Basis.init_ok (h:=T.aux) plan
  rw [←hm] at e
  rw [←ha] at d
  have mainAt := executeAt (C:=C) (I:=I) (σ:=σ) (H:=D) (c:=Basis.primary) (l:=false)
    (pc.down (show front.length+4≤front.length+5 by omega))
    (WordBootCell.embedded front finish tail 4 (by decide)) e
  have auxAt := executeAt (C:=C) (I:=I) (σ:=σ) (H:=D.save false x) (c:=Basis.init) (l:=true)
    pc (WordBootCell.embedded front finish tail 5 (by decide)) d
  rw [show setupFee r w (grand u)=18+((primaryFee (r*w+1) (grand u)+1)+
    (initFee r (r*w+1+grand u) w+1)) by unfold setupFee;omega]
  refine ⟨_,k.append (.more mainAt (.one auxAt)),
    ⟨plan.blocks,plan.width,Basis.transfer aux.table,?_,?_,?_⟩,plan,out,num,?_,?_⟩
  · intro i hi
    change get x .digit 0 i 0=_
    rw [main _ hi]
    unfold panel mainStore
    split
    · rfl
    exact (ite_eq_left (by omega)).symm
  · intro i c
    unfold array;split
    · exact Basis.norm _ _ _
    exact Nat.zero_le _
  · intro i
    unfold panel mainStore
    split
    · exact Nat.zero_le _
    dsimp only
    split
    · exact bound _
    exact Nat.zero_le _
  · change x .gram=_
    apply bank
    intro t i j st si sj
    rw [free _ _ _ _ st si sj (by simp),p.extData.keep _ _ _ _ st si sj (by simp)]
  rw [p.exactAux] at aux
  exact aux


def first : List Code := setup++finish
def firstFee (m n r w : Nat) := 14+m*17+setupFee r w n

variable [Lean.Grind.IntModule P] [LE P] [DecidableLE P] [DecidableEq P]
  [Std.IsLinearOrder P] [Lean.Grind.OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

theorem native (front tail : List Code) (pc : Small b (front.length+9))
    (big : 4≤u.m) (room : Small b (r*blockWidth (grand u)+1+grand u))
    (fit : Fits b (launch u L)) (bound : ∀j,(ext u L j).natAbs≤K)
    (ms : labelAt σ (.reg 0)=u.m) (gs : labelAt σ (.reg 1)=u.g)
    (cs : labelAt σ (.reg 4)=count u)
    (stored : ∀j<count u,get H.main .digit j 0 0=line u L j)
    (dims : WordWidthCount.Ready H (grand u) r) :
    ∃D, Run C I (front++first++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+10))) (firstFee u.m (grand u) r (blockWidth (grand u))) ∧
      Seeded u L H D r (blockWidth (grand u)) K := by
  have len : (front++setup).length=front.length+4 := by rw [List.length_append];rfl
  obtain ⟨A,t0,ok⟩ := run (C:=C) (I:=I) front (finish++tail) (pc.down (by omega))
    big (room.down (by omega)) fit ms gs cs stored dims
  obtain ⟨B,t1,k⟩ := install (C:=C) (I:=I) (σ:=σ) (front++setup) tail
    (pc.down (by rw [len])) ok room bound
  rw [len] at t1
  simp only [List.append_assoc] at t0 t1
  refine ⟨B,?_,k⟩
  unfold first
  simp only [List.append_assoc]
  exact t0.append t1

#print axioms native

end WordRAM.Native.Launch
