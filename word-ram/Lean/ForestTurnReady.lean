import ForestTurnPhysical
/-!
# Closing the exceptional one-child branch without a new cut

The old alternative activation is part of the recorded backward node;
the catalogue therefore certifies prices for the entire forward set.
No gap between two unconstrained neutral vertices is required.
-/
namespace ForestLine.Executable.Desk.LiveState
open Lean.Grind ParityCode ParityPrice ParityGuard ParityProjection ParityClipGraft
  ParityUnits Book
variable {F P : Type} [Field F] [IntModule P] [LE P] {sc : Scalars P}
  {a : Desk F P} {i j d r : Nat}
  (v : a.LiveState sc) (o : a.Oriented)
  (t : a.s.Turning sc d r) (hit : Touch a.shelf.M r d)

omit [IntModule P] [LE P] in
theorem swingIdle (idle : (a.swing d r).s.g.role i = .idle) :
    a.s.g.role i = .idle ∧ a.s.g.block i ≠ a.s.g.block d := by
  change (a.s.reorient d).g.role i = .idle at idle
  by_cases h : a.s.g.block i = a.s.g.block d
  · simp only [reorient,ite_eq_left h] at idle
    split at idle <;> contradiction
  rw [Turning.outside h] at idle
  exact ⟨idle,h⟩

include v

theorem swingNeutral : (a.swing d r).neutral := by
  intro i mem idle x sx eq
  obtain ⟨old,out⟩ := swingIdle idle
  change a.s.g.block x = a.s.g.block i at eq
  have ex : a.s.g.block x ≠ a.s.g.block d := fun h => out (eq.symm.trans h)
  exact v.idle _ mem old x ((Turning.outside ex).symm.trans sx) eq

include t
theorem swingMarked : (a.swing d r).marked := by
  intro i mi
  obtain ⟨x,sx,eq⟩ := v.active i mi
  exact ⟨_,t.carries sx,(t.group x).trans eq⟩

include o hit

theorem swingLinks : (a.swing d r).s.Links (a.swing d r).shelf.M := by
  intro i z mi pi'
  change (a.s.reorient d).g.role i = .plus at mi
  change (a.s.reorient d).prev (a.s.g.block i) = some z at pi'
  change Touch _ z ((a.s.reorient d).gate (a.s.g.block i))
  by_cases center : a.s.g.block i = a.s.g.block d
  · rw [center,t.earlier] at pi'
    cases pi'
    rw [center,show (a.s.reorient d).gate (a.s.g.block d) = d by simp [reorient]]
    have nd : r ≠ a.s.entry d := fun e => t.outer ((congrArg _ e).trans t.marked.2)
    exact swingTouch nd (Ne.symm t.different) hit
  rw [Turning.outside center] at mi
  have same : (a.s.reorient d).gate (a.s.g.block i) = a.s.gate (a.s.g.block i) := by
    simp only [reorient,ite_eq_right center]
  rw [same]
  change (a.s.prev _).map _ = some _ at pi'
  cases h : a.s.prev (a.s.g.block i) with
  | none => simp [h] at pi'
  | some y =>
    rw [h,Option.map_some] at pi'
    cases pi'
    have old := v.links _ _ mi h
    by_cases e : y = d
    · subst y
      rw [redirect,ite_eq_left rfl]
      have dis := v.protect i d d r mi t.sends h t.parent center (Ne.symm t.outer)
        (by rw [AddCommMonoid.add_comm]; exact t.tight) (or_comm.mp hit)
      exact or_comm.mp (swingDivert v o t hit (or_comm.mp old) dis)
    rw [redirect,ite_eq_right e]
    have ne : y ≠ a.s.entry d := by
      intro w
      exact t.off (w ▸ (v.book.parent _ _ mi h).1)
    have ex : a.s.gate (a.s.g.block i) ≠ a.s.entry d := by
      intro w
      exact center (((v.book.entrance mi h).2.symm.trans (congrArg _ w)).trans t.marked.2)
    exact swingTouch ne ex old

theorem swingGrounded {R : Type} {A : R → Nat → F} {rs : List R} {xs : List Nat}
    (g : a.shelf.Grounded A rs xs) (bud : d ∈ a.shelf.D ∨ d ∈ a.shelf.E) :
    (a.swing d r).shelf.Grounded A rs xs := by
  refine ⟨g.part,g.real,?_,swingSparse v o t hit⟩
  have nd : a.shelf.E.Nodup := (List.nodup_append.mp (List.nodup_append.mp v.sparse.1).2.1).2.1
  refine ParityInsertFlow.project g.table nd (a.operation d r) ⟨t.different,?_⟩
  rcases bud with m|m
  · have p := o.1 _ (List.mem_append_right _ m)
    simpa [operation,create,p] using m
  have p := o.2 _ (List.mem_append_right _ m)
  simpa [operation,create,p] using m

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem swingCalm : (a.swing d r).s.Calm (a.swing d r).shelf.M := by
  intro i j mi mj ext tie edge
  have old := v.book.parent _ _ t.sends t.parent
  have sr : (a.s.reorient d).g.role r = .plus := (Turning.outside t.outer).trans old.1
  have gap : (a.s.reorient d).g.block r ≠ (a.s.reorient d).g.block (a.s.entry d) :=
    fun e => t.outer (e.trans t.marked.2)
  have eq : (a.s.reorient d).g.h i + (a.s.reorient d).g.h j =
      (a.s.reorient d).g.h r + (a.s.reorient d).g.h (a.s.entry d) :=
    tie.trans old.2.2.2.symm
  have no := swingCleared v o t hit
  rcases t.catalogue.uniquePair mi mj sr t.newPort ext gap eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact no edge
  exact no (or_comm.mp edge)

theorem swung : (a.swing d r).LiveState sc :=
  ⟨swingSparse v o t hit,t.catalogue,v.swingLinks o t hit,v.bound,
    Book.Calm.protectedSide t.catalogue (v.swingCalm o t hit),swingFeasible t v,
    v.swingMarked t,v.swingNeutral⟩

variable [DecidableEq F] [DecidableEq P]

theorem swingNoMeet : (a.swing d r).meet = none :=
  (v.swung o t hit).exactMeet.mpr (v.swingCalm o t hit)

theorem swingDrop : (a.swing d r).quota < a.quota := by
  have has : a.meet.isSome := by
    cases e : a.meet with
    | some => rfl
    | none =>
      exact False.elim (v.missed e _ _ (v.book.parent _ _ t.sends t.parent).1
        t.sends t.outer t.tight hit)
  have le : ((a.swing d r).domain .idle).length ≤ (a.domain .idle).length := by
    apply ParityForecast.distinct_cost ((v.swung o t hit).sparse.1.filter _)
    intro i m
    obtain ⟨b,e⟩ := List.mem_filter.mp m
    exact List.mem_filter.mpr ⟨b,decide_eq_true (swingIdle (a:=a) (d:=d) (r:=r)
      (of_decide_eq_true e)).1⟩
  rw [quota,quota,v.swingNoMeet o t hit,ite_eq_left has]
  simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte]
  omega

#print axioms swingIdle
#print axioms swingNeutral
#print axioms swingMarked
#print axioms swingLinks
#print axioms swingGrounded
#print axioms swingCalm
#print axioms swung
#print axioms swingNoMeet
#print axioms swingDrop
end ForestLine.Executable.Desk.LiveState
