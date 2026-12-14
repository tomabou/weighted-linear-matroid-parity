import ForestDesk
import ForestShelfFeasible

/-!
# Exact local obstruction to losing an old receiver

Two parent-to-child contacts can interfere in a fold only when
their parents are a tight exterior pair and the gates of their
children have a physical edge. The weaker invariant below is
vacuous on an empty forest and after a successful contraction.
In particular it imposes no separation between idle coordinates.
-/
namespace ForestLine.Executable
open Lean.Grind ParityPrice ParityCode ParityGuard ParityUnits ParitySenderTrack
  ParityExplore
variable {F P : Type} {c : Cutout} {t d i j k r x y : Nat}
  [Field F] [IntModule P] [LE P] {sc : Scalars P}

namespace Book
variable {s : Book P} {M : Nat → Nat → F}

def Protected (s : Book P) (M : Nat → Nat → F) : Prop :=
  ∀ a b r z, s.g.role a = .plus → s.g.role b = .plus →
    s.prev (s.g.block a) = some r → s.prev (s.g.block b) = some z →
    Outside s.g a b → Outside s.g r z →
    s.g.h r + s.g.h z = 0 → Touch M r z →
    ¬Touch M (s.gate (s.g.block a)) (s.gate (s.g.block b))

omit [LE P] in
theorem freeRoots (h : ∀ i, s.g.role i = .plus → s.prev (s.g.block i) = none) :
    s.Protected M := by
  intro a b r z ma _ e
  exact False.elim ((Option.some_ne_none _) (e.symm.trans (h a ma)))

theorem Calm.protectedSide (v : s.Catalogue sc) (h : s.Calm M) : s.Protected M := by
  intro a b r z ma mb pa pb _ out eq hit
  exact False.elim (h _ _ (v.parent _ _ ma pa).1 (v.parent _ _ mb pb).1 out eq hit)

#print axioms freeRoots
#print axioms Calm.protectedSide
end Book

namespace Desk
structure LiveState (a : Desk F P) (sc : Scalars P) : Prop where
  sparse : a.shelf.Sparse
  book : a.s.Catalogue sc
  links : a.s.Links a.shelf.M
  bound : a.unrestricted
  protect : a.s.Protected a.shelf.M
  dual : Feasible a.s.g a.shelf.M
  active : a.marked
  idle : a.neutral

namespace LiveState
variable {a : Desk F P} (v : a.LiveState sc)
include v

theorem live (m : a.s.g.role i = .plus) : i ∈ a.shelf.axes :=
  v.bound i (v.book.candidate m)

theorem notIdle (m : a.s.candidate i = true) : a.s.g.role i ≠ .idle := by
  obtain ⟨x,sx,eq⟩ := v.active i m
  exact fun e => v.idle _ (v.bound i m) e x sx eq

theorem free (fresh : a.shelf.Fresh (a.tag c t d)) : a.s.fresh t d :=
  ⟨Bool.eq_false_iff.mpr (fun m => fresh.1 (v.bound t m)),
    Bool.eq_false_iff.mpr (fun m => fresh.2.1 (v.bound d m)),fresh.2.2⟩

theorem receives (sx : a.s.g.role x = .plus)
    (e : a.s.prev (a.s.g.block x) = some r) :
    a.s.Passive a.shelf.axes (a.s.gate (a.s.g.block x)) ∧
    a.s.g.block (a.s.gate (a.s.g.block x)) = a.s.g.block x ∧
    a.s.g.h r + a.s.g.h (a.s.gate (a.s.g.block x)) = 0 := by
  have m := v.book.entrance sx e
  have pair := (v.book.parent x r sx e).2.2
  exact ⟨⟨v.bound _ m.1,.inl m.1,pair.1⟩,m.2,pair.2⟩

theorem across (off : Outside a.s.g i j) (e : Touch a.shelf.M i j) :
    0 ≤ a.s.g.h i + a.s.g.h j := by
  rcases e with l|r
  · exact v.dual i j off l
  rw [AddCommMonoid.add_comm]
  exact v.dual j i (Ne.symm off) r

theorem gated (z : Touch a.shelf.M i j) :
    ParityNonzero.edge a.shelf.M a.shelf.rows a.shelf.cols i j := by
  rcases z with l|r
  · exact .inl ⟨(v.sparse.2 i j l).1,(v.sparse.2 i j l).2,l⟩
  · exact .inr ⟨(v.sparse.2 j i r).1,(v.sparse.2 j i r).2,r⟩


#print axioms live
#print axioms notIdle
#print axioms free
#print axioms receives
#print axioms across
#print axioms gated
end LiveState

variable [LT P] [Std.IsLinearOrder P] [OrderedAdd P]

theorem Sound.upgrade {u : Input F P} {a : Desk F P} (v : a.Sound u sc) :
    a.LiveState sc := by
  refine ⟨v.sparse,v.book,v.links,v.bound,?_,v.dual,v.active,v.idle⟩
  intro i j r z mi mj pi pj off _ eq _ contact
  obtain ⟨ri,gi,ti⟩ := v.receives mi pi
  obtain ⟨rj,gj,tj⟩ := v.receives mj pj
  have diff : Outside a.s.g (a.s.gate (a.s.g.block i)) (a.s.gate (a.s.g.block j)) :=
    fun e => off ((gi.symm.trans e).trans gj)
  have gt := v.passive _ _ ri rj diff contact
  grind only

#print axioms Sound.upgrade
end Desk
end ForestLine.Executable
