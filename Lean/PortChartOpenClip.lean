import PortChartOpenMouth

/-! Every old vertex still having an exterior neighbor had one already. The mixed rank-one correction is covered in both directions, including when it creates a previously zero entry. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityGuard ParityProjection
open ForestLine (Touch)
open ForestLine.Executable (Desk Book Shelf Clip Cutout Fork Roster Frontline)
open ForestLine.Executable.Desk (Response)
variable {F P : Type} [Field F] {a : Desk F P} {pool : Nat → Roster}
  {i j k r x y d t b : Nat} {c : Cutout}
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000


variable [IntModule P] [LE P] {sc : Scalars P} {v : ParityUnits.Units a.s.g Nat}

namespace Protection
variable (fresh : a.shelf.Fresh (a.tag c t b))
    (state : a.LiveState sc)
    (hit : Touch (a.clip c t b).shelf.M i j) (out : Outside (a.clip c t b).s.g i j)
    (prev : v.prev=a.s.prev) (f : Fork v x y c)

include fresh hit out state prev f in
theorem origin (mi : i∈a.shelf.axes) :
    ∃ z, Touch a.shelf.M i z ∧ Outside a.s.g i z := by
  have gate {r : Nat} (st : a.s.before c=some r) (ext : (a.tag c t b).inside i=false)
      (edge : Touch a.shelf.M i (a.tag c t b).gate) :
      ∃ z, Touch a.shelf.M i z ∧ Outside a.s.g i z := by
    refine ⟨a.s.mouth c,edge,?_⟩
    intro eq
    have on : (a.tag c t b).inside i=true :=
      (Shelf.inside fresh mi).mpr (eq.symm ▸ (Book.opening state.book prev f st).2.1)
    exact Bool.false_ne_true (ext.symm.trans on)
  rcases label fresh state hit.symm (Ne.symm out) with mj|⟨eq,valid⟩
  · by_cases old : Touch a.shelf.M i j
    · exact ⟨j,old,separate fresh out mi mj⟩
    have changed : ¬ ((a.clip c t b).shelf.M i j = a.shelf.M i j ∧
        (a.clip c t b).shelf.M j i = a.shelf.M j i) := by
      intro same
      unfold Touch at hit
      rw [same.1,same.2] at hit
      exact old hit
    cases m : (a.tag c t b).inside j with
    | false =>
      obtain ⟨r,st,on,_,parent⟩ := Shelf.mixed fresh mi mj m changed
      have outer := (Book.opening state.book prev f (r:=r) st).1
      exact ⟨r,parent.symm,fun eq=>outer (eq ▸ (Shelf.inside fresh mi).mp on)⟩
    | true =>
      have ext : (a.tag c t b).inside i=false := Bool.eq_false_iff.mpr
        (fun on=>out ((center fresh mi on).trans (center fresh mj m).symm))
      obtain ⟨r,st,_,link,_⟩ := Shelf.mixed fresh mj mi ext (fun same=>changed same.symm)
      exact gate st ext link
  subst j
  obtain ⟨r,st⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr valid)
  have ext := (external fresh state hit.symm (Ne.symm out) (a.s.stemKey c t b).2).2
  exact gate st ext (Shelf.copiedBud state.sparse fresh mi st hit)

include fresh hit out state prev f in
theorem retained (old : Shield a pool) (plan : a.s.Plan c t b) (mi : i∈a.shelf.axes) :
    Exposed (a.clip c t b) pool i := by
  obtain ⟨z,nz,diff⟩ := origin fresh state hit out prev f mi
  obtain ⟨nt,nb⟩ := Shelf.freed fresh mi
  rcases old _ _ nz diff with exposed|⟨idle,sites⟩
  · left
    apply (plan.named nb).mpr
    by_cases active : a.s.activeKey c (a.s.g.block i)
    · exact .inl ⟨exposed,active,mouth fresh state hit out prev f⟩
    exact .inr ⟨exposed,active⟩
  have off : ¬a.s.activeKey c (a.s.g.block i) := by
    intro enabled
    obtain ⟨k,send,eq⟩ := f.points enabled
    exact state.idle _ mi idle k send eq
  have key : (a.clip c t b).s.g.block i=a.s.g.block i :=
    (Book.oldAxis fresh mi).2.trans (ite_eq_right off)
  refine .inr ⟨?_,?_⟩
  · change (a.s.fold c t b).g.role i=.idle
    simp only [Book.fold,ite_eq_right (show ¬(i=t ∨ i=b) from _root_.not_or.mpr ⟨nt,nb⟩),ite_eq_right off,idle]
  intro q m now eq
  obtain ⟨active,rest,_,held⟩ := Desk.LiveState.idleOrigin fresh m now
  exact sites _ active rest (held.symm.trans (eq.trans key))

#print axioms origin
#print axioms retained
end Protection

theorem Shield.clip (old : Shield a pool) (state : a.LiveState sc)
    (prev : v.prev=a.s.prev) (dep : v.depth=a.s.depth) (f : Fork v x y c)
    (fresh : a.shelf.Fresh (a.tag c t b)) : Shield (a.clip c t b) pool := by
  intro i j hit out
  rcases Protection.label fresh state hit out with oldSite|⟨eq,valid⟩
  · have plan := state.book.plan prev dep f (state.free fresh)
    exact Protection.retained fresh state hit out prev f old plan oldSite
  left
  subst i
  change (a.s.fold c t b).candidate b=true
  simp only [Book.fold,↓reduceIte,Option.isSome_iff_ne_none]
  exact valid

#print axioms Shield.clip
end PortChart.Exit
