import ParityFrontier

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-! A genuine union need not contain the two endpoints of the
detected edge. A singleton enclosure can preserve the entire real
partition and the reached set. One extra bit pays for the latter. -/
namespace ParityFrontierRound
open Lean.Grind ParityExplore ParityFrontier ParityGuard ParityBud ParityCode ParityCollision
variable {F P Q : Type} [Field F] [DecidableEq F] [IntModule Q] [LE Q] [LT Q] [DecidableEq Q]
    {u : Input F P} {p q : Panel F Q} {A : List Nat} {x y : Nat}

def budget (p : Panel F Q) (A : List Nat) :=
  2 * work p A + if (meet p).isSome then 1 else 0

inductive Fold (A : List Nat) (p q : Panel F Q) : Prop where
  | union {i j : Nat} (different : Outside p.g i j) (h : Merge A p q i j)
  | clear (c : Coarser A p q) (miss : meet q = none)

theorem bounded (u : Input F P) (p : Panel F Q) :
    budget p (ends (lines u)) < 8 * (lines u).length + 2 := by
  have h := ParityFrontier.bounded u p
  unfold budget
  split <;> omega

omit [DecidableEq F] [DecidableEq Q] in
theorem noninc (nd : A.Nodup) (c : Coarser A p q) : work q A ≤ work p A := by
  obtain ⟨left,right⟩ := subset c
  exact Nat.add_le_add
    (ParityForecast.distinct_cost (nd.filter _) (fun _ h => left h))
    (ParityForecast.distinct_cost (nd.filter _) (fun _ h => right h))

theorem strict (lt : work q A < work p A) : budget q A < budget p A := by
  unfold budget
  split <;> split <;> omega

theorem merge (nd : A.Nodup) (hit : meet p = some (x,y)) (step : Fold A p q) :
    budget q A < budget p A := by
  cases step with
  | union diff j => exact strict (ParityFrontier.merge nd j diff)
  | clear c m =>
    have h := noninc nd c
    simp only [budget,hit,m,Option.isSome_some,Option.isSome_none,↓reduceIte,Bool.false_eq_true]
    omega

theorem grow (nd : A.Nodup) (step : Grow A p q y) : budget q A < budget p A :=
  strict (ParityFrontier.grow nd step)

#print axioms bounded
#print axioms noninc
#print axioms strict
#print axioms merge
#print axioms grow
end ParityFrontierRound
