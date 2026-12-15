import WordBiasCapture
namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
  WordForest25 ForestLine.Executable WordRelative WordRelative.Signed
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source WordRadixTrace WordTags 
open PortController (grand)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {a : Sheet F P}
  {b f m r w W : Nat} {H : File b} {σ : State b f}
  {C : Codec F f} {I : InputROM b f} {code : List Code}
  {V : Store} {M : Nat → Int} {dec : Coord→Option Nat}
  {h : Enabled T sc u a} {x : a.line.desk.s.Sender}
  {o y : Nat→Int} {i j k : Nat}


namespace Origin
open Alarm (bias halfTag Label Ground)
open Stitch (putAt before Resident)
open Linear (Rule RoomFor)
open WordClockMin (hgt)
open WordSize (mainAxis maxPrice)
open WordBootAuxCPU (atPC)
variable {K n d : Nat} {X Y : ParityPrice.Lex P} {α β : Nat→Int}
    {z t : Int} {v : Coord→Int} {D : File b}

open Bias (Focused)
open Virtual (StateOf vector prices)
open WordAudit.Clock.Cap (Offer)
open WordBootGate (captureAt ownEnv captured)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open WordWide (lit)
variable {L R : Nat→Nat} {N : Nat} {left right : Adr}


open WordBootGate (save)
def stamp : Cmd := .store .gram (lit 13) .zero (lit 1) (.reg .hit)
def post : List Code :=
  [.lit .labels 1,.lit .scale (-1),.execute false stamp,
    .compute false .hit (.add (.reg .hit) (.reg .labels))]

theorem publish (front tail : List Code) (pc : Small b (front.length+3))
    (tab : TripleTable H V M (m+1) r w K)
    (a : ReadyAt H m) (size : Small b 66) (room : Small b (m+1)) :
    ∃D,Run C I (front++post++tail) (atPC σ H front.length) (.step (atPC σ D (front.length+4))) (41) ∧
      TripleTable D V M (m+1) r w K ∧ ReadyAt D (m+1) ∧ Low32.Const D.env ∧
      D.main .gram = (put H.main .gram 13 0 1 m) .gram := by
  let A := save H .labels 1
  let B := save A .scale (-1)
  let U := B.save false (put H.main .gram 13 0 1 m)
  let D := save U .hit (m+1:Nat)
  have ent (j : Nat) (hj : j<4) := WordBootCell.embedded front (post) tail j hj
  have ok (j : Nat) (hj : j<4) := pc.down (show front.length+j≤front.length+3 by omega)
  have f1 : Fits b 1 := size.down (by decide)
  have f2 : Fits b (-1) := size.down (by decide)
  have t0 := litAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.labels)
    (ok 0 (by decide)) (ent 0 (by decide)) f1
  have t1 := litAt (C:=C) (I:=I) (σ:=σ) (H:=A) (dst:=.scale)
    (ok 1 (by decide)) (ent 1 (by decide)) f2
  have cin : Low32.Const B.env := ⟨decode f1,decode f2,size⟩
  have emit : Exec B.main B.env (stamp) U.main (33) := by
    exact .store (cin.literal 13 (by decide)) zero_read (cin.literal 1 (by decide))
      (var_read (show atReg B.env .hit m from a.top))
  have t2 := Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=B) (l:=false) (c:=stamp)
    (ok 2 (by decide)) (ent 2 (by decide)) emit
  have inc : Eval U.main U.env (.add (.reg .hit) (.reg .labels)) (m+1:Nat) 3 := by
    rw [Int.natCast_add]
    exact .add (var_read (show atReg B.env .hit m from a.top)) (var_read cin.one) (room.down (by omega))
  have t3 := compAt (C:=C) (I:=I) (σ:=σ) (H:=U) (r:=.hit)
    pc (ent 3 (by decide)) inc (nat_fits room)
  rw [show 41=1+(1+(33+1+5)) by omega]
  refine ⟨D,.more t0 (.more t1 (.more t2 (.one t3))),
    ⟨tab.br,tab.bw,tab.aux,?_,tab.norm,tab.size⟩,
    ⟨ownEnv U .hit (nat_fits room),a.blk,a.dig⟩,⟨cin.one,cin.neg,size⟩,
    rfl⟩
  intro j hj;unfold get;rw [show D.main .digit=H.main .digit by funext u v w; change (put H.main .gram 13 0 1 m) .digit u v w=_;simp [put]];exact tab.main _ hj




def issue (left right : Adr) := prep left right ++ Dynamic.text entries 1 1 ++ post
def fee (r w m:Nat) := 2174+Dynamic.fee r w m 4

theorem append {y : Sheet F P}
    (front tail:List Code) (pc:Small b (front.length+34))
    (p : Chosen sc u a V M dec L R N (labelAt σ left) (labelAt σ right) X)
    (st : StateOf H V M m r w K L R N) (cfg : ReadyAt H m) (size : Small b 66)
    (cover : ∀c l,dec c=some l→l∈Ground u)
    (oo : WordClockMin.o y= -X) (bb : y.line.desk.shelf.B=a.line.desk.shelf.B)
    (small : (mainAxis sc).Small K (WordClockMin.o y))
    (room : RoomFor b 4 1 K w 1 1) (sm : Small b (m+1)) :
    ∃D q V' M',Run C I (front++issue left right++tail) (atPC σ H front.length)
      (.step (atPC σ D (front.length+35))) q ∧ q≤fee r w m ∧
      TripleTable D V' M' (m+1) r w K ∧ ReadyAt D (m+1) ∧ Low32.Const D.env ∧
      D.main .gram=(put H.main .gram 13 0 1 m) .gram ∧
      get D.main .gram 13 0 1=m ∧
      Focused sc u y V' M' dec (m+1) m ∧
      Resident sc (Ground u) V' M' dec (m+1) m (WordClockMin.o y) ∧
      (∀l<m,V' l=V l ∧ M' l=M l) := by
  obtain ⟨z,v,form,focus,live⟩:=rule p st cover oo bb small
  have len₁ : (prep left right).length=8:=rfl
  have len₂ : (Dynamic.text entries 1 1).length=23:=rfl
  obtain ⟨A,t₁,s₁,g₁,cn,raw,fr⟩:=setupAt (C:=C) (I:=I) front
    (Dynamic.text entries 1 1++post++tail) (pc.down (by omega)) p st cfg size
  obtain ⟨B,q,t₂,e,s₂,gr,_,env⟩:=Dynamic.update (C:=C) (I:=I) (σ:=σ)
    (front++prep left right) (post++tail) (pc.down (by rw [List.length_append,len₁];simp [entries]))
    s₁ form room g₁.top g₁.blk g₁.dig cn (by simp [debt]) raw
  have g₂ : ReadyAt B m:=
    ⟨(env .hit (by decide) (by decide) (by decide) (by decide) (by decide)).trans g₁.top,
    (env .blk (by decide) (by decide) (by decide) (by decide) (by decide)).trans g₁.blk,
    (env .dig (by decide) (by decide) (by decide) (by decide) (by decide)).trans g₁.dig⟩
  obtain ⟨D,t₃,s₃,g₃,cn',fr'⟩:=publish (C:=C) (I:=I) (σ:=σ)
    (front++prep left right++Dynamic.text entries 1 1) tail
    (pc.down (by simp only [List.length_append,len₁,len₂];omega)) s₂ g₂ size sm
  have carried : D.main .gram=(put H.main .gram 13 0 1 m) .gram:=by
    rw [fr'];funext j k l;simp [put,gr,fr]
  have stored : get D.main .gram 13 0 1=m:=by
    unfold get;rw [carried]
    exact written (size.down (by decide)) small_zero (size.down (by decide)) cfg.top.fit
  simp only [List.length_append,len₁,len₂] at t₂ t₃
  simp only [issue,List.append_assoc] at t₁ t₂ t₃ ⊢
  refine ⟨D,_,_,_,t₁.append (t₂.append t₃),?_,s₃,g₃,cn',carried,stored,focus,live,?_⟩
  · change q≤2101+Dynamic.fee r w m 4 at e
    unfold fee;omega
  exact fun _ l=>⟨before _ _ l,before _ _ l⟩

#print axioms append
end Origin
end WordRAM.Native
