import ParityRawExample
import ParityEncounter

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-! Both continuations are genuinely reached, and some instances
require more than the first price step despite having defect two. -/
namespace ParityEncounterExample
open ParityRawExample ParityRapidExample ParityEncounter ParityCode
def inspect (u : Input Rat Rat) : Nat × Option Answer :=
  match run u half with
  | .solved a => (0,some a)
  | .merge _ _ => (1,none)
  | .rebuild _ _ => (2,none)
  | .failed => (3,none)

set_option maxRecDepth 20000
theorem merge : inspect (small true) = (1,none) := by decide +kernel
theorem rebuild : inspect bigger = (2,none) := by decide +kernel
theorem terminal : inspect (small false) = (0,some (some [(0,1),(6,7)])) := by decide +kernel

theorem real : (small false).right (some [(0,1),(6,7)]) := by
  have a := terminal
  unfold inspect at a
  cases e : run (small false) half <;> simp [e] at a
  exact (sound (small false) half (a ▸ e)).2

theorem cannot_skip :
    ∃ u : Input Rat Rat, u.Legal ∧ ∃ t z, run u half = .merge t z ∧
      ¬ ParityBridge.Basis (ParityPad.matrix u) u.rows (ParityRaw.basis u z t) := by
  have raw := ParityRawExample.counter
  have seen := merge
  unfold inspect at seen
  cases e : run (small true) half with
  | merge t z =>
    refine ⟨_,legal true,t,z,e,?_⟩
    unfold run at e
    rw [if_neg (by decide : ¬(small true).m%2 = 1)] at e
    cases p : ParityBeginning.first (small true) half with
    | none => rw [p] at e; contradiction
    | some t' =>
      rw [p] at e
      dsimp only at e
      split at e
      · contradiction
      cases q : ParityGrowthSolve.run (small true) half t' with
      | none => rw [q] at e; contradiction
      | some z' =>
        rw [q] at e
        dsimp only at e
        split at e
        · cases e
          simp [ParityRawExample.inspect,p,q] at raw
          rw [raw.2.1]
          exact not_basis
        · split at e <;> contradiction
  | _ => simp [e] at seen

#print axioms merge
#print axioms rebuild
#print axioms terminal
#print axioms real
#print axioms cannot_skip
end ParityEncounterExample
