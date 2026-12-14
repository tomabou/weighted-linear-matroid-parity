import PortChartPositionCarry
import PortChartCorresponds
import PortChartBusy

/-! One physical forward search carries the exact roster words, the
real-label correspondence, and every already-created gauge chart.
The only chart construction delegated here is a genuinely born cut. -/
namespace PortChart.Exit.Reopen.Gauge
open Lean.Grind ParityCode ParityPrice ForestLine.Executable
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s z : Frontline F P} {w : Books P}
  {xs : Nat→List Nat}

def PositionBirthAt (sc : Scalars P) (u : Input F P) (s : Frontline F P) (w : Books P) :=
  ∀ {i j r : Nat},s.desk.meet=some (i,j) → s.desk.ancestorAt i=s.desk.ancestorAt j →
  let c := s.desk.indexedFork i j
  let t := s.desk.vacant
  s.desk.s.before c=some r→∃ Z,
    Positioned sc u (s.desk.clip c t (t+1)).shelf
      (w.folder s.desk c t (t+1)) (Desk.spare w.cs) Z

theorem positionedStepLocal (old : PositionedAll sc u s.desk.shelf w)
    (base : OpenPhase sc u s w) (clear : Sweeper.Clear s) (step : s.next=some z)
    (birth : PositionBirthAt sc u s w) : PositionedAll sc u z.desk.shelf (w.next s) := by
  unfold Frontline.next at step
  unfold Books.next
  cases hit : s.desk.meet with
  | none =>
    rw [hit] at step
    cases e : s.desk.discover with
    | none => simp [e] at step
    | some ij =>
      obtain ⟨i,j⟩ := ij
      simp only [e,Option.some.injEq] at step
      subst z
      exact old
  | some ij =>
    obtain ⟨i,j⟩ := ij
    rw [hit] at step
    by_cases same : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left same,Option.some.injEq] at step
      subst z
      let c := s.desk.indexedFork i j
      let t := s.desk.vacant
      let how := s.desk.route s.mark c
      have resp : how=.fuse := (clear.structural base hit same).1
      change PositionedAll sc u (how.apply s.desk c t (t+1)).shelf
        (w.respond s.desk c t (t+1) how)
      rw [resp]
      exact positionedFolder old base (base.base.armed.ready.live.forkRead hit same)
        (s.desk.fresh c) (fun _ st=>birth hit same st)
    simp [same] at step

def PositionSearch (sc : Scalars P) (u : Input F P) (s : Frontline F P) (w : Books P)
    (xs : Nat→List Nat) :=
  Corresponds u s.desk ∧ Bountiful u s.desk s.mark w xs ∧
    PositionedAll sc u s.desk.shelf w

def PositionConstruct (sc : Scalars P) (u : Input F P) :=
  ∀ {s : Frontline F P} {w : Books P} {xs : Nat→List Nat},
    OpenPhase sc u s w → Cabinet s w → Season s w →
    Sweeper.Clear s → PositionSearch sc u s w xs → PositionBirthAt sc u s w

theorem positionSearchHook (mkChart : PositionConstruct sc u) :
    Sweeper.Hook sc u pencil (PositionSearch sc u) := by
  have semantic := trackBusy sc u
  refine ⟨?_,?_,?_⟩
  · intro s w δ xs base cab season old closed time positive
    refine ⟨old.1.clock δ,semantic.clock base cab season old.2.1 closed time positive,?_⟩
    intro k mk
    obtain ⟨z,stand⟩ := old.2.2 k mk
    exact ⟨z,positionedClock stand base cab mk δ⟩
  · intro s z w xs base cab season old clear step
    exact ⟨old.1.step base clear step,semantic.next base cab season old.2.1 clear step,
      positionedStepLocal old.2.2 base clear step (mkChart base cab season clear old)⟩
  intro s z w xs base cab season old sweep
  refine ⟨old.1.pass sweep,semantic.sweep base cab season old.2.1 sweep,?_⟩
  intro k mk
  obtain ⟨z,stand⟩ := old.2.2 k mk
  exact ⟨z,positionedPass stand mk sweep⟩

theorem positionSearchRun (mkChart : PositionConstruct sc u)
    (base : OpenPhase sc u s w) (clear : Sweeper.Clear s) (cab : Cabinet s w)
    (paid : w.paidAll) (init : PositionSearch sc u s w xs) :
    let z := Sweeper.solve sc s w
    PositionSearch sc u z.1 z.2 (Sweeper.record pencil sc (3*s.width) s w xs) :=
  Sweeper.carry (positionSearchHook mkChart) base clear cab paid init

#print axioms positionSearchHook
#print axioms positionSearchRun
end PortChart.Exit.Reopen.Gauge
