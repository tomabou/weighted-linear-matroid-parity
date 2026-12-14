import PortChartBoundaryAxis
/-! A nonzero tight contact on a retired bud is paid at its old tip.
The homogeneous matrix equation forces a second, interior term. -/
namespace PortChart.Boundary
open Lean.Grind ParityRank ParityBridge ParityInsertAug ParityNonzero
set_option maxHeartbeats 3800000
set_option maxRecDepth 7100
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] {M N : Nat→Nat→F} {X Y R C Z : List Nat}
  {x y i j r t : Nat}

open ParityBud ForestLine.CutShear
open ParityPivotDual (col diagonal)
open ParityTight (sep_symm)
variable {P : Type} [IntModule P] [LE P] [LT P]
  [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {S : Nat→Nat→Bool} {q p u : Nat→P} {cs U V : List Nat}
  {a b k : Nat}

variable {W : List Nat} {m : Nat→Nat} {A B : Nat→Nat→F} {s : Nat→P}
  {d e z : Nat}


theorem TightTable.relay (w : TightTable A B R C U V S q cs p s m)
    (mt : t∈R) (md : d∈C) (my : y∈V)
    (on₀ : S k t=true) (off : S k y=false)
    (core : A t d≠0) (face : ∀ i∈U,i≠d→A t i≠0→S k i=true)
    (neq : d≠y) (hit : B d y≠0)
    (fee : sep S q cs t y=p t+s y) :
    ∃ i∈C,S k i=true ∧ A t i≠0 ∧ B i y≠0 ∧ sep S q cs i y= -p i+s y := by
  have away : t≠y := fun h=>Bool.false_ne_true (off.symm.trans (h ▸ on₀))
  have eq := w.moved t mt y my away
  have vanish : lin C (fun i=>A t i*B i y)=0 := by
    rw [eq]
    split
    · next q₀ =>
      exact Classical.byContradiction (fun h=>
        Bool.false_ne_true (off.symm.trans (face _ q₀ neq.symm h)))
    rfl
  obtain ⟨i,mi,ni,support,nonzero⟩:=different (List.nodup_append.mp w.distinct).2.1 vanish md core hit
  exact ⟨i,mi,face _ (w.cols mi) ni support,support,nonzero,
    (w.visits mt my fee mi nonzero support).2⟩

#print axioms TightTable.relay
end PortChart.Boundary
