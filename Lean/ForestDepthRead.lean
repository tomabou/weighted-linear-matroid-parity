import ForestCoreCard

/-! Remove the proof-only choice of an initial topological numbering
from both the readout and the executable fold. Parent travel is
truncated by the length of the actual sender roster, including
multiple senders within one compressed unit. -/
namespace ForestLine.Executable
open Lean.Grind ParityPrice ParityCode ParityGrowth ParityGrowthSolve
  ParityGuard ParitySenderTrack ParityUnits

def stepsToRoot (f : Nat → Nat) (prev : Nat → Option Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,k =>
    match prev k with
    | none => 0
    | some i => stepsToRoot f prev n (f i) + 1

variable {Q : Type} {g : Frame Nat Nat Q} {u : Units g Nat} {x y i : Nat}
  {xs R : List Nat}

theorem stepsToRoot_distance (a : Way u i xs x) (t : Nat) (h : xs.length ≤ t) :
    stepsToRoot g.block u.prev t (g.block x) =
      stepsToRoot g.block u.prev (t-xs.length) (g.block i) + xs.length := by
  induction a with
  | last => simp
  | @next _ _ js _ _ e _ ih =>
    rw [List.length_cons] at h ⊢
    rw [ih (by omega),show t-js.length = (t-(js.length+1))+1 by omega,stepsToRoot,e]
    simp only
    omega

theorem stepsToRoot_read (a : Way u i xs x) (p : u.prev (g.block i) = none)
    (t : Nat) (h : xs.length ≤ t) :
    stepsToRoot g.block u.prev t (g.block x) = xs.length := by
  rw [stepsToRoot_distance a t h]
  cases t-xs.length with
  | zero => simp [stepsToRoot]
  | succ => simp [stepsToRoot,p]

theorem counted (r : ∀ i, g.role i = .plus → i ∈ R)
    (sx : g.role x = .plus) (n : Nat) (h : R.length ≤ n+1) :
    stepsToRoot g.block u.prev n (g.block x) = (track u x).2.length := by
  obtain ⟨p,a⟩ := generated u sx
  have sub : ((track u x).1 :: (track u x).2) ⊆ R := by
    intro j m
    rcases List.mem_cons.mp m with e|e
    · exact e.symm ▸ r _ (ParitySenderTrack.start a)
    exact r _ (pointOn a e)
  have b := ParityDefect.subset_bound (steps a) sub
  rw [List.length_cons] at b
  exact stepsToRoot_read a p _ (by omega)

theorem countedPrior (r : ∀ i, g.role i = .plus → i ∈ R) (sx : g.role x = .plus)
    (p : u.prev (g.block x) = some y) :
    stepsToRoot g.block u.prev R.length (g.block y) <
      stepsToRoot g.block u.prev R.length (g.block x) := by
  have e := counted (u:=u) r sx (R.length+1) (by omega)
  rw [stepsToRoot,p] at e
  rw [counted (u:=u) r sx _ (by omega)]
  exact Nat.lt_of_succ_le (Nat.le_of_eq e)

#print axioms stepsToRoot_distance
#print axioms stepsToRoot_read
#print axioms counted
#print axioms countedPrior

end ForestLine.Executable
