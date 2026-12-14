import ParityGrowthFork

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-!
Why a one-sided collision with the same branch point has to be
immediate. Parent pointers are allowed to persist across price changes.
-/
namespace ParityBranch
open Lean.Grind ParityCode ParityGrowth ParityGrowthLift ParityGrowthSolve
  ParityGrowthFork ParitySenderTrack ParityGuard ParityUnits
variable {K L Q : Type} {g : Frame Nat K Q} {units : Units g L}
  {j x : Nat} {xs : List Nat} [IntModule Q] [LE Q] [LT Q]
  [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]

/- An alternating parent path to the opposite side has odd length.
If it has length at least three, the final parent is strictly higher. -/
omit [IntModule Q] [OrderedAdd Q] in
theorem chain (B : List Nat)
    (side : ∀ i j, g.role j = .plus → units.prev (g.block j) = some i →
      (i ∈ B ↔ j ∉ B))
    (rise : ∀ i j k, g.role j = .plus → g.role k = .plus →
      units.prev (g.block j) = some i → units.prev (g.block k) = some j → g.h i < g.h k)
    (p : Way units j xs x) (opposite : j ∈ B ↔ x ∉ B) :
    ∃ y, units.prev (g.block x) = some y ∧ g.h j ≤ g.h y ∧
      (g.h j = g.h y → xs.length = 1) := by
  generalize len : xs.length = n
  induction n using Nat.strongRecOn generalizing xs j with
  | ind n ih =>
    cases p with
    | last => grind
    | @next j a as x sa ea rest =>
      cases rest with
      | last => exact ⟨j,ea,Std.le_refl _,fun _ => by simp at len; omega⟩
      | @next a b bs x sb eb endPath =>
        have l := side j a sa ea
        have r := side a b sb eb
        have up := rise j a b sa sb ea eb
        obtain ⟨y,ey,le,_⟩ := ih bs.length (by simp at len; omega) endPath (by grind) rfl
        exact ⟨y,ey,by grind,fun _ => by grind⟩

theorem forced (B : List Nat) (gate : Nat → Nat)
    (link : ∀ i j, g.role j = .plus → units.prev (g.block j) = some i →
      (i ∈ B ↔ j ∉ B) ∧ g.h i + g.h (gate j) = 0)
    (rise : ∀ i j k, g.role j = .plus → g.role k = .plus →
      units.prev (g.block j) = some i → units.prev (g.block k) = some j → g.h i < g.h k)
    (tilt : ∀ i j, g.role i = .plus → units.prev (g.block i) = some j → g.h i ≤ g.h (gate i))
    (p : Way units j xs x) (opposite : j ∈ B ↔ x ∉ B) (hit : g.h j + g.h x = 0) :
    xs.length = 1 := by
  obtain ⟨y,e,le,eq⟩ := chain B (fun i j a h => (link i j a h).1) rise p opposite
  have a := ParitySenderTrack.finish p
  have b := tilt x y a e
  have c := (link y x a e).2
  exact eq (by grind)

#print axioms chain
#print axioms forced
end ParityBranch
