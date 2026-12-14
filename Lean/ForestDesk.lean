import ForestCertifiedBooks
import ForestFoldGap

/-!
The external loop requires neither an indexed oracle for paths,
nor a reconstructed panel at each edit. Its complete mutable state
is the physical shelf and an array directory. In particular, this
state contains no potential, tags, certificates, arrival history,
or choice of witness carried from the preceding panel.
-/
namespace ForestLine.Executable
open Lean.Grind ParityPrice ParityCode ParityGuard ParityUnits ParitySenderTrack
  ParityExplore
variable {F P : Type} {c : Cutout} {t d i j k r x y : Nat}

structure Desk (F P : Type) where
  shelf : Shelf F
  s : Book P

namespace Desk
variable (a : Desk F P)

def tag (c : Cutout) (t d : Nat) :=
  c.clip a.s.g.block a.s.prev (fun i => a.s.gate (a.s.g.block i)) t d

def clip [Field F] [IntModule P] [LE P] (c : Cutout) (t d : Nat) : Desk F P :=
  ⟨a.shelf.applyClip (a.tag c t d),a.s.fold c t d⟩

def unrestricted := ∀ i, a.s.candidate i = true → i ∈ a.shelf.axes

def marked := ∀ i, a.s.candidate i = true →
  ∃ x, a.s.g.role x = .plus ∧ a.s.g.block x = a.s.g.block i

def neutral := ∀ i ∈ a.shelf.axes, a.s.g.role i = .idle →
  ∀ x, a.s.g.role x = .plus → a.s.g.block x ≠ a.s.g.block i

variable [Field F] [IntModule P] [LE P] [LT P] {sc : Scalars P}

structure Sound (a : Desk F P) (u : Input F P) (sc : Scalars P) : Prop where
  rep : a.shelf.Represents u
  sparse : a.shelf.Sparse
  book : a.s.Catalogue sc
  links : a.s.Links a.shelf.M
  bound : a.unrestricted
  passive : a.s.Gap a.shelf.axes a.shelf.M
  dual : Feasible a.s.g a.shelf.M
  active : a.marked
  idle : a.neutral

namespace Sound
variable {u : Input F P} {a : Desk F P} (v : a.Sound u sc)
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

end Sound
end Desk
end ForestLine.Executable
