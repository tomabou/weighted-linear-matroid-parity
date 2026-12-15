import BoardTrack
import ForestDirect
/-!
Both actual direct-collision projections of the physical desk take place
at the old price. A scrub preserves every role. A swing redirects all
parent pointers to its previous entrance, so it is the roster turn
followed by an address change. No assertion about matrix support is
made, or needed, in this accounting proof.
-/
namespace BoardCalendar.Log
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
variable {F P : Type} [Field F] {s : Log F P} {d r i : Nat}

def scrub (s : Log F P) (d r : Nat) : Log F P := s.rebind (s.desk.scrub d r)

def swing (s : Log F P) (d r : Nat) : Log F P :=
  s.enter (s.desk.swing d r) fun i =>
    decide (s.desk.s.g.block i = s.desk.s.g.block d ∧ d = d)

def roster (s : Log F P) (d : Nat) : Roster :=
  ⟨d,s.desk.shelf.axes.filter (fun i => decide (s.desk.s.candidate i = true ∧ i ≠ d))⟩

omit [Field F] in
theorem roster_eq (m : i ∈ s.desk.shelf.axes) :
    (s.roster d).send d i ↔ s.desk.s.candidate i = true ∧ i ≠ d := by
  simp only [Roster.send,roster,↓reduceIte,List.mem_filter,m,decide_eq_true_eq,true_and]

theorem swing_eq (m : i ∈ s.desk.shelf.axes) :
    (s.desk.swing d r).s.g.role i = (s.turn (s.roster d) r).desk.s.g.role i := by
  have same := roster_eq (d:=d) m
  change (if s.desk.s.g.block i = s.desk.s.g.block d then
            if s.desk.s.candidate i = true ∧ i ≠ d then Role.plus else Role.minus
          else s.desk.s.g.role i) =
    (if s.desk.s.g.block i = s.desk.s.g.block d then
            if (s.roster d).send d i then Role.plus else Role.minus
          else s.desk.s.g.role i)
  simp only [same]

variable [IntModule P] [LE P] {sc : Scalars P}

theorem scrubbed : History sc s (s.scrub d r) :=
  History.layout (List.Perm.refl _) (List.Perm.refl _) (fun _ _ => rfl) (fun _ _ => rfl)

theorem swung (p : s.desk.s.Turning sc d r) (rev : s.finalStage d = false) :
    History sc s (s.swing d r) := by
  obtain ⟨n,back⟩ := p.reverse
  apply History.thenDo (History.turn (s.roster d) r n back rev)
  change History sc _ ((s.turn (s.roster d) r).rebind (s.desk.swing d r))
  exact History.layout (List.Perm.refl _) (List.Perm.refl _) (fun _ m => swing_eq m)
    (fun _ _ => rfl)

#print axioms swung
#print axioms scrubbed
end BoardCalendar.Log
