import PortChartOpenEdges

/-! No newly hidden mouth, nor a new tip, retains an exterior contact. The column-gate and row-gate cases use the actual Schur border formula, not a postulated contact mask. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityGuard ParityProjection
open ForestLine (Touch)
open ForestLine.Executable (Desk Book Shelf Clip Cutout Fork Roster Frontline)
open ForestLine.Executable.Desk (Response)
variable {F P : Type} [Field F] {a : Desk F P} {pool : Nat → Roster}
  {i j k r x y d t b : Nat} {c : Cutout}
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000


namespace Protection
variable {e : Clip} {s : Shelf F}

theorem shut (sparse : s.Sparse) (fresh : s.Fresh e) (stem : e.stem=some r)
    (gate : Touch s.M r e.gate) (inside : e.inside e.gate=true)
    (old : i∈s.axes) (out : e.inside i=false) : ¬Touch (s.applyClip e).M i e.gate := by
  have ⟨it,ib⟩ := Shelf.freed fresh old
  have ⟨gt,gb⟩ := Shelf.freed fresh (Shelf.places sparse gate).2
  rw [Shelf.applyClip,stem]
  dsimp only
  rcases gate with h|h
  · rw [ite_eq_left (sparse.2 _ _ h).1]
    have z : s.M e.gate i=0 := Classical.byContradiction fun nz=>
      Shelf.noCross sparse (sparse.2 _ _ nz).1 (sparse.2 _ _ h).2
    exact ForestLine.Border.gate h inside out z it ib gt gb
  rw [ite_eq_right (show r∉s.rows from fun m=>Shelf.noCross sparse m (sparse.2 _ _ h).2)]
  have z : turn s.M e.gate i=0 := Classical.byContradiction fun nz=>
    Shelf.noCross sparse (sparse.2 _ _ h).1 (sparse.2 i e.gate nz).2
  simp only [Shelf.prepare,Touch,ParityInsert.transpose]
  exact fun hit=>ForestLine.Border.gate (M:=turn s.M) h inside out z it ib gt gb hit.symm

variable [IntModule P] [LE P] {sc : Scalars P} {v : ParityUnits.Units a.s.g Nat}
    (fresh : a.shelf.Fresh (a.tag c t b))
    (state : a.LiveState sc)
    (hit : Touch (a.clip c t b).shelf.M i j) (out : Outside (a.clip c t b).s.g i j)

include fresh in
theorem center (old : i∈a.shelf.axes) (inside : (a.tag c t b).inside i=true) :
    (a.clip c t b).s.g.block i=a.s.tipKey c :=
  (Book.oldAxis fresh old).2.trans (Book.fused ((Shelf.inside fresh old).mp inside))

include fresh out in
theorem separate (mi : i∈a.shelf.axes) (mj : j∈a.shelf.axes) :
    Outside a.s.g i j := by
  intro eq
  apply out
  change (a.s.fold c t b).g.block i=(a.s.fold c t b).g.block j
  rw [(Book.oldAxis fresh mi).2,(Book.oldAxis fresh mj).2]
  simp only [ForestLine.Executable.Cutout.fuse,eq]

include fresh hit out state in
theorem external (key : (a.clip c t b).s.g.block i=a.s.tipKey c) :
    j∈a.shelf.axes ∧ (a.tag c t b).inside j=false := by
  have m := (Shelf.places (Shelf.sparse state.sparse fresh) hit).2
  rcases Shelf.axisRead.mp m with old|⟨_,new⟩
  · exact ⟨old,Bool.eq_false_iff.mpr (fun e=>out (key.trans (center fresh old e).symm))⟩
  change j=t ∨ j=b at new
  have sides := a.s.stemKey c t b
  rcases new with rfl|rfl
  · exact False.elim (out (key.trans sides.1.symm))
  exact False.elim (out (key.trans sides.2.symm))

include fresh hit out state in
theorem mouth (prev : v.prev=a.s.prev) (f : Fork v x y c) :
    a.s.before c=none ∨ i≠a.s.mouth c := by
  cases st : a.s.before c with
  | none => exact .inl rfl
  | some r =>
    right
    intro eq;subst i
    have gate := (state.oldStem prev f st).2.2
    have axis := (Shelf.places state.sparse gate).2
    have inside : (a.tag c t b).inside (a.s.mouth c)=true :=
      (Shelf.inside fresh axis).mpr (Book.opening state.book prev f st).2.1
    obtain ⟨old,off⟩ := external fresh state hit out (center fresh axis inside)
    exact shut state.sparse fresh st gate inside old off hit.symm

include fresh hit out state in
theorem label : i∈a.shelf.axes ∨ (i=b ∧ a.s.before c≠none) := by
  have m := (Shelf.places (Shelf.sparse state.sparse fresh) hit).1
  rcases Shelf.axisRead.mp m with old|⟨st,new⟩
  · exact .inl old
  change i=t ∨ i=b at new
  rcases new with rfl|rfl
  · obtain ⟨old,off⟩ := external fresh state hit out (a.s.stemKey c i b).1
    obtain ⟨r,p⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr st)
    exact False.elim (Shelf.noTip state.sparse fresh old p off hit.symm)
  exact .inr ⟨rfl,st⟩

#print axioms shut
#print axioms mouth
#print axioms label
end Protection
end PortChart.Exit
