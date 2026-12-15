import WordGaugeSweep
/-! A direct contact transfer for the auxiliary equality labels.
The old label is addressed by *the postcontact center key*. Selected
real columns read the mate, not the old raw price. -/
namespace PortChart.Exit.Reopen.Gauge.Word
open Lean.Grind ParityCode ParityPrice ParityBud ParityBR ParityRoute ForestChain
  ParityShieldPort ParityConnectGate ParityPeelPass ParityLayout
  ForestLine.Executable PortChart.Street Heritage
open Spine (depths)
open PortController (grand)
open ForestLine (coeff)
open ParityPriceRead (Enc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {s : Frontline F P} {w : Books P} {h : Harvest F P}
  {k i j l x y m n r : Nat} {b d : Bool} {g : Tray F}
  {routes : Nat→List Nat} {B : List Nat} {c : Wheel} {sc : Scalars P} {z : Disc}


variable {p q : Lex P} {f t : Nat→Int} {a e : Nat}
def WordOf (sc : Scalars P) (n : Nat) (p : Lex P) (f : Nat→Int) (a : Nat) :=
  (∀i,(f i).natAbs ≤ a) ∧ Enc sc p (code f (List.range n))

theorem WordOf.minus (s : WordOf sc n p f a) (r : WordOf sc n q t e) :
    WordOf sc n (p-q) (fun i=>f i-t i) (a+e) := by
  refine ⟨fun i=>by have l:=s.1 i;have m:=r.1 i;dsimp;omega,?_⟩
  rw [PortChartRebase.codeMinus,Int.sub_eq_add_neg,show p-q=p+ -q by grind only]
  exact ParityPriceRead.add sc s.2 (ParityPriceRead.neg sc r.2)

theorem WordOf.negative (s : WordOf sc n p f a) :
    WordOf sc n (-p) (fun i=> -f i) a := by
  have z : WordOf sc n 0 (fun _=>0) 0 := by
    refine ⟨fun _=>Nat.le_refl _,?_⟩
    rw [ParityChain.code_zero _ _ (fun _ _=>rfl),Enc,IntModule.zero_zsmul]
    change (0:P)+0=0;grind only
  have sub := z.minus s
  simpa only [show (0:Lex P)-p= -p by grind only,Int.zero_sub,Nat.zero_add] using sub

theorem WordOf.decode (s : WordOf sc n p f a) (bd : a≤15) (mi : i<n) :
    digits sc n p i=f i := by
  rw [digits,ParityPriceRead.decode sc s.2]
  exact restore (fun j=>Nat.le_trans (s.1 j) bd) _ i (List.mem_range.mpr mi)

/-- Reading an old scalar through a balanced observer is legitimate here:
subtracting a small, known delta from the certified new scalar yields
a small old code. No arbitrary scalar equality is lifted. -/
theorem previous (s : Fine sc n p a) (mov : WordOf sc n (p-q) f e) (bd : a+e≤15) :
    Fine sc n q (a+e) ∧ ∀i<n,digits sc n p i = digits sc n q i + f i := by
  have now : WordOf sc n p (digits sc n p) a := s.recover (by omega)
  have before := now.minus mov
  rw [show p-(p-q)=q by grind only] at before
  refine ⟨⟨_,before⟩,?_⟩
  intro i mi
  rw [before.decode bd mi]
  omega

def delta (h : Harvest F P) (k : Nat) := ParityBud.price h.board.a (h.cutReal k)
theorem shift (A : h.Contact sc u) (m : k∈h.board.cs) :
    WordOf sc (grand u) (delta h k) (h.shiftDigits k) 2 := by
  refine ⟨?_,A.shiftEnc m⟩
  intro i
  unfold Harvest.shiftDigits
  have s := smallCoeff h.board.B i
  split <;> omega

theorem interior (A : h.Contact sc u) (mk : k∈h.board.cs)
    (on : (reserve h.board).sets k x=true) (real : x∈ends (graph u)) :
    Ground u h.ledger k (x/2) := by
  have m := A.annotation.rosterOrder.mem_iff.mpr mk
  have eq : h.ledger.sets k x=true :=
    (A.realZone real).symm.trans ((maskAxis _ k (A.vault.scope _ m _ on)).symm.trans on)
  have pairOn := PortLaunch.fullPair A.phase.even (realBound A.phase.even real)
  refine ⟨(bothEnds pairOn).1,?_⟩
  have cases : x=2*(x/2) ∨ x=2*(x/2)+1 := by omega
  rcases cases with c|c
  · exact (congrArg _ c.symm).trans eq
  exact (A.phase.base.escrow.toNetwork.real _ mk _ pairOn).trans
    ((congrArg (h.ledger.sets k) c.symm).trans eq)

theorem flipped (A : h.Contact sc u) (mk : k∈h.board.cs)
    (on : (reserve h.board).sets k x=true)
    (sel : x∈h.board.R++h.board.Z) :
    WordOf sc (grand u) (H (reserve h.board) x-H h.ledger (ForestLine.mate x))
      (fun i=> -ParityGrowth.digit (x/2) (h.shiftDigits k (x/2)) i) 2 := by
  have real := (A.selectedReal.mp sel).1
  have gg := interior A mk on real
  have pairOn := PortLaunch.fullPair A.phase.even (realBound A.phase.even real)
  have cases : (x=2*(x/2) ∧ ForestLine.mate x=2*(x/2)+1) ∨
      (x=2*(x/2)+1 ∧ ForestLine.mate x=2*(x/2)) := by unfold ForestLine.mate;omega
  have selBoth : 2*(x/2)∈h.board.R++h.board.Z ∧ 2*(x/2)+1∈h.board.R++h.board.Z := by
    have p := A.closedPairs mk pairOn
    have yes : x∈h.cutReal k := List.mem_filter.mpr
      ⟨sel,(maskAxis _ _ (Spine.realAxisContact A sel)).symm.trans on⟩
    rcases cases with t|t
    · have h₀ : 2*(x/2)∈h.cutReal k := t.1 ▸ yes
      exact ⟨(List.mem_filter.mp h₀).1,(List.mem_filter.mp (p.mp h₀)).1⟩
    have h₀ : 2*(x/2)+1∈h.cutReal k := t.1 ▸ yes
    exact ⟨(List.mem_filter.mp (p.mpr h₀)).1,(List.mem_filter.mp h₀).1⟩
  have fee : WordOf sc (grand u) (h.ledger.p (2*(x/2))+h.ledger.p (2*(x/2)+1))
      (ParityGrowth.digit (x/2) (h.shiftDigits k (x/2))) 2 := by
    refine ⟨?_,shortCodeContact A mk gg selBoth.1 selBoth.2⟩
    intro i
    have z := (shift A mk).1 (x/2)
    unfold ParityGrowth.digit;split <;> omega
  have depth := Heritage.depthEqContact A (Spine.realAxisContact A sel)
  rw [h.ledger.present (a:=h.front.desk) (Desk.realAxis
    (A.phase.base.armed.ready.table.part.subset real))] at depth
  have matchD : depths h.ledger x=depths h.ledger (ForestLine.mate x) := by
    apply depthRead
    intro i m
    have e := A.phase.base.escrow.toNetwork.real _ m _ pairOn
    change h.ledger.sets i (2*(x/2))=h.ledger.sets i (2*(x/2)+1) at e
    rcases cases with t|t <;> grind only
  have fx : (reserve h.board).p x= -h.ledger.p x := A.flipped sel
  have same : H (reserve h.board) x-H h.ledger (ForestLine.mate x)=
      -(h.ledger.p (2*(x/2))+h.ledger.p (2*(x/2)+1)) := by
    change (reserve h.board).p x-depths (reserve h.board) x-
      (h.ledger.p (ForestLine.mate x)-depths h.ledger (ForestLine.mate x))=_
    rw [fx,depth,matchD]
    rcases cases with t|t <;> grind only
  rw [same];exact fee.negative

#print axioms flipped
end PortChart.Exit.Reopen.Gauge.Word
