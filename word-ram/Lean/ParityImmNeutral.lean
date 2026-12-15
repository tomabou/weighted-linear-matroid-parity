import ParityFrontier
import ParityImmPanel

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
An immediate contraction changes the graph, but leaves the partition
and the reached set on original points unchanged. Thus the old fuel
cannot justify recursion at this step.
-/
namespace ImmNeutral
open Lean.Grind ParityCode ParityPrice ParityGrowthSolve ParityPricePlain
  ParityCollision ParityBud ImmReady ParityFrontier

variable {F P : Type} (u : Input F P) [Field F] [IntModule P] [LE P] [DecidableEq F]
  [DecidableLE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  [DecidableEq P] (sc : Scalars P)
  {t : ParityInit.Table Nat F} {z : Result P} {r g a : Nat} (b : Ready u t z r g a)
  (v : ParityPriceEvent.Valid u sc t) (w : Certificate u sc t z)
  (out : ParityGrowthSolve.run u sc t = some z)

local notation "A" => ends (lines u)
local notation "p" => ParityGrowthLift.panel u sc v w
local notation "q" => ImmPanel.panel u sc b v w out

theorem same (i : Nat) (hi : i ∈ A) : (p).g.block i = (q).g.block i :=
  (ParityGrowthWide.outside u i hi).trans (ImmFrame.names u t z g a _ i hi).symm

theorem marks (i : Nat) (hi : i ∈ A) : reached p i ↔ reached q i := by
  have d := ImmPanel.patch u sc b v w out
  have role (j : Nat) : (q).g.role j = .plus ↔ (p).g.role j = .plus := d.role j
  simp only [reached,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,sj,e⟩
    have sj' := (role j).mpr sj
    refine ⟨j,(ImmPanel.valid u sc b v w out).live j sj',sj',?_⟩
    rw [← same u sc b v w out j hj,← same u sc b v w out i hi]
    exact e
  · rintro ⟨j,_,sj,e⟩
    have sj' := (role j).mp sj
    have hj := (ParityGrowthLift.valid u sc v w).live j sj'
    refine ⟨j,hj,sj',?_⟩
    rw [same u sc b v w out j hj,same u sc b v w out i hi]
    exact e

theorem coarser : Coarser A p q := by
  refine ⟨?_,fun i hi => (marks u sc b v w out i hi).mp⟩
  intro i hi j hj e
  rw [← same u sc b v w out i hi,← same u sc b v w out j hj]
  exact e

theorem reverse : Coarser A q p := by
  refine ⟨?_,fun i hi => (marks u sc b v w out i hi).mpr⟩
  intro i hi j hj e
  rw [same u sc b v w out i hi,same u sc b v w out j hj]
  exact e

theorem flat : work p A = work q A := by
  have nd : (A).Nodup := ParityPad.nd u
  obtain ⟨a₁,a₂⟩ := ParityFrontier.subset (coarser u sc b v w out)
  obtain ⟨b₁,b₂⟩ := ParityFrontier.subset (reverse u sc b v w out)
  exact Nat.le_antisymm
    (Nat.add_le_add (ParityForecast.distinct_cost (nd.filter _) (fun _ h => b₁ h))
      (ParityForecast.distinct_cost (nd.filter _) (fun _ h => b₂ h)))
    (Nat.add_le_add (ParityForecast.distinct_cost (nd.filter _) (fun _ h => a₁ h))
      (ParityForecast.distinct_cost (nd.filter _) (fun _ h => a₂ h)))

theorem obstruction : ¬Merge A p q z.x z.y := by
  intro m
  obtain ⟨⟨ne,_⟩,_⟩ := ParitySenderScan.found _ _
    (ParityExplore.dis (ParityGrowthLift.valid u sc v w)) (ParityGrowthLift.meet u sc v w)
  have lt : work q A < work p A := ParityFrontier.merge (ParityPad.nd u) m ne
  rw [flat u sc b v w out] at lt
  exact Nat.lt_irrefl _ lt

#print axioms same
#print axioms marks
#print axioms coarser
#print axioms reverse
#print axioms flat
#print axioms obstruction
end ImmNeutral
