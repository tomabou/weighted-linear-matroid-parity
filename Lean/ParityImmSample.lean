import ParityImmRun
import ParityEncounterExample

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ImmSample
open ParityRawExample
def measure : Option (List Rat) := (ImmRun.run (small true) ParityRapidExample.half).map (fun y =>
    [y.x.main,y.x.aux,(y.q 3).main,(y.q 3).aux,y.M 4 25,y.M 24 6,y.M 24 7])
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
theorem moved : measure = some [6, 16760832, 6, 16760832, 1, -1, -1] := by decide +kernel
def flag :=
  match ParityEncounter.run (small true) ParityRapidExample.half with
  | .merge _ z => ParityGrowthFork.immediate z
  | _ => false

theorem real_obstruction :
    ∃ (t : ParityInit.Table Nat Rat) (z : ParityGrowthSolve.Result Rat)
        (h : ParityEncounter.Pending (small true) ParityRapidExample.half t z)
        (m : ParityGrowthFork.immediate z = true),
      ParityEncounter.run (small true) ParityRapidExample.half = .merge t z ∧
      let b := ImmReady.ready (small true) ParityRapidExample.half h.1 h.2.2.2 m
      let p := ParityGrowthLift.panel (small true) ParityRapidExample.half h.1 h.2.2.2
      let q := ImmPanel.panel (small true) ParityRapidExample.half b h.1 h.2.2.2 h.2.2.1
      let A := ParityBud.ends (ParityCollision.lines (small true))
      ¬ParityFrontier.Merge A p q z.x z.y ∧
        ParityFrontier.work p A = ParityFrontier.work q A ∧
        ParityFrontierRound.budget q A < ParityFrontierRound.budget p A := by
  have act : flag = true := by decide +kernel
  unfold flag at act
  cases e : ParityEncounter.run (small true) ParityRapidExample.half with
  | merge t z =>
    rw [e] at act
    have im : ParityGrowthFork.immediate z = true := act
    obtain ⟨h,y,_,f,lt,_⟩ := ImmRun.from_input _ _ e im
    let b := ImmReady.ready _ _ h.1 h.2.2.2 im
    exact ⟨t,z,h,im,rfl,ImmNeutral.obstruction _ _ b h.1 h.2.2.2 h.2.2.1,
      ImmNeutral.flat _ _ b h.1 h.2.2.2 h.2.2.1,lt⟩
  | _ => simp [e] at act

#print axioms moved
#print axioms real_obstruction
end ImmSample
