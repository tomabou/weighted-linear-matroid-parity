import PortChartOpenClip

/-! The hidden-exterior-zero invariant under caller-provided fusions, the complete no-clock run and external clock ticks. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityGuard ParityProjection
open ForestLine (Touch)
open ForestLine.Executable (Desk Book Shelf Clip Cutout Fork Roster Frontline)
open ForestLine.Executable.Desk (Response)
variable {F P : Type} [Field F] {a : Desk F P} {pool : Nat → Roster}
  {i j k r x y d t b : Nat} {c : Cutout}
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000


variable [IntModule P] [LE P] {sc : Scalars P} {mark : Nat → Option Nat}
    {s z : Frontline F P} {R : Type} {A : R → Nat → F} {rs : List R} {xs : List Nat}
    [Std.IsLinearOrder P] [LT P] [Std.LawfulOrderLT P] [OrderedAdd P]

namespace Shield
theorem applied {response : Response}
    (old : Shield a pool) (state : a.LiveState sc) (orient : a.Oriented)
    (f : Fork state.family i j c) (ok : a.Admissible sc c response)
    (fresh : a.shelf.Fresh (a.tag c t b)) :
    Shield (response.apply a c t b) pool := by
  cases ok with
  | fuse _ => exact old.clip state rfl rfl f fresh
  | swing turn nz _ => exact old.swing state orient turn nz
  | scrub direct _ => exact old.scrub state direct

variable [DecidableEq F] [DecidableEq P] (old : Shield s.desk s.pool)
    (ar : s.Armed sc A rs xs)
include old ar

theorem fuseAt (hit : s.desk.meet=some (i,j)) (same : s.desk.ancestorAt i=s.desk.ancestorAt j)
    (fresh : s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t b)) :
    Shield (s.fuseAt i j t b).desk (s.fuseAt i j t b).pool := by
  have f := ar.ready.live.forkRead hit same
  exact old.applied ar.ready.live ar.ready.side f (ar.ready.live.routed ar.ready.active hit f) fresh

theorem step (e : s.next=some z) : Shield z.desk z.pool := by
  unfold Frontline.next at e
  cases m : s.desk.meet with
  | none =>
    rw [m] at e
    cases q : s.desk.discover with
    | none => simp [q] at e
    | some p =>
      obtain ⟨i,j⟩ := p
      simp only [q,Option.some.injEq] at e
      subst z
      obtain ⟨_,_,idle,_,hit⟩ := ar.ready.live.discovered q
      exact old.wake ar.ready.live (Shelf.places ar.ready.live.sparse hit).2 idle i
  | some p =>
    obtain ⟨i,j⟩ := p
    rw [m] at e
    by_cases same : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left same,Option.some.injEq] at e
      subst z
      exact old.fuseAt ar m same (s.desk.fresh _)
    simp [same] at e

theorem progress (m : Frontline.Progress s z) : Shield z.desk z.pool := by
  induction m with
  | stop => exact old
  | go e _ ih => exact ih (old.step ar e) (ar.next e)

theorem run : Shield s.run.last.desk s.run.last.pool :=
  old.progress ar ar.ready.runs.progress

theorem runOpen : OpenEdges s.run.last.desk := (old.run ar).openEdges

#print axioms fuseAt
#print axioms run
#print axioms runOpen
end Shield
end PortChart.Exit
