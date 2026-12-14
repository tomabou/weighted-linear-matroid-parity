import ForestResponse

/-!
# A nonsingular two-parent corner suffices for one physical fold

This is weaker than excluding all touching gates.  It applies, in
particular, at a simultaneous zero-price retirement and direct tie.
The scalar `cross` always reads the nonzero orientation if one exists.
-/
namespace ForestLine.Executable
open Lean.Grind ParityPrice ParityCode ParityGuard ParityUnits
variable {F P : Type} [Field F] {s : Shelf F} {i j : Nat}

def cross (M : Nat → Nat → F) (i j : Nat) : F := M i j + M j i

theorem cross_swap (M : Nat → Nat → F) (i j : Nat) : cross M i j = cross M j i :=
  AddCommMonoid.add_comm _ _

theorem cross_row (sp : s.Sparse) (m : i ∈ s.rows) (j : Nat) :
    cross s.M i j = s.M i j := by
  have z : s.M j i = 0 := Classical.byContradiction (fun e =>
    Shelf.noCross sp m (sp.2 _ _ e).2)
  rw [cross,z,AddCommMonoid.add_zero]

theorem cross_col (sp : s.Sparse) (m : j ∈ s.cols) (i : Nat) :
    cross s.M i j = s.M i j := by
  have z : s.M j i = 0 := Classical.byContradiction (fun e =>
    Shelf.noCross sp (sp.2 _ _ e).1 m)
  rw [cross,z,AddCommMonoid.add_zero]

theorem cross_touch (sp : s.Sparse) (i j : Nat) : cross s.M i j ≠ 0 ↔ Touch s.M i j := by
  constructor
  · intro nz
    by_cases e : s.M i j = 0
    · right
      simpa only [cross,e,AddCommMonoid.zero_add] using nz
    exact .inl e
  rintro (l|r)
  · rw [cross_row sp (sp.2 _ _ l).1]
    exact l
  rw [cross_swap,cross_row sp (sp.2 _ _ r).1]
  exact r

variable [IntModule P] [LE P] {sc : Scalars P}

def Book.Corner (b : Book P) (M : Nat → Nat → F) : Prop :=
  ∀ a c r z, b.g.role a = .plus → b.g.role c = .plus →
    b.prev (b.g.block a) = some r → b.prev (b.g.block c) = some z →
    Outside b.g a c → Outside b.g r z →
    b.g.h r + b.g.h z = 0 → Touch M r z →
    Touch M (b.entry a) (b.entry c) →
    cross M z (b.entry c) * cross M r (b.entry a) ≠
      cross M z r * cross M (b.entry c) (b.entry a)

omit [LE P] in
theorem Book.Protected.corner {b : Book P} {M : Nat → Nat → F} (h : b.Protected M) :
    b.Corner M := by
  intro i j r z mi mj pi pj diff off eq tie gates
  exact False.elim (h _ _ _ _ mi mj pi pj diff off eq tie gates)

structure Desk.Unsealed (a : Desk F P) (sc : Scalars P) : Prop where
  sparse : a.shelf.Sparse
  book : a.s.Catalogue sc
  links : a.s.Links a.shelf.M
  bound : a.unrestricted
  corner : a.s.Corner a.shelf.M
  dual : Feasible a.s.g a.shelf.M
  active : a.marked
  idle : a.neutral

theorem Desk.LiveState.unsealed {a : Desk F P} (v : a.LiveState sc) : a.Unsealed sc :=
  ⟨v.sparse,v.book,v.links,v.bound,v.protect.corner,v.dual,v.active,v.idle⟩

#print axioms cross_swap
#print axioms cross_row
#print axioms cross_col
#print axioms cross_touch
#print axioms Book.Protected.corner
#print axioms Desk.LiveState.unsealed
end ForestLine.Executable
