import ForestDirectLedger

/-! A strictly positive-gap parent elimination. Unlike a usual scrub,
this sweep never changes any tight exterior entry. It applies also to
transposed charts and dummy recipients. -/
namespace ForestLine.Executable.Desk
open Lean.Grind ParityPrice ParityCode ParityGuard ParityProjection ParityUnits
  ParityClipGraft
variable {F P : Type} [Field F] {a : Desk F P} {i j y r : Nat}


variable [IntModule P] [LE P] {sc : Scalars P}

structure Eager (a : Desk F P) (y r : Nat) : Prop where
  plus : a.s.g.role y = .plus
  parent : a.s.prev (a.s.g.block y) = some r
  hit : Touch a.shelf.M r y
  calm : a.s.Calm a.shelf.M

namespace Eager
variable (p : a.Eager y r) (v : a.LiveState sc) (o : a.Oriented)
include p v

theorem scrubDifferent : y ≠ a.s.entry y := by
  intro e
  exact (v.book.parent _ _ p.plus p.parent).2.2.1 ((congrArg a.s.g.role e).symm.trans p.plus)

theorem scrubOuter : a.s.g.block r ≠ a.s.g.block y := by
  intro e
  have lt := (v.book.parent _ _ p.plus p.parent).2.1
  rw [e] at lt
  exact Nat.lt_irrefl _ lt

include o

theorem scrubFront : Front a.s.g a.shelf.axes (a.scrub y r).shelf.M := by
  have fr := o.front v.sparse
  have z : Touch a.shelf.M r (a.s.entry y) := v.links _ _ p.plus p.parent
  have step := (outgoing (i:=y) (s:=a.s) fr z).1
  have q := (aimed (s:=a.s) fr step p.hit).1
  exact transfer (e:=a.clearOp y r) fr q (v.live p.plus) (v.book.entrance p.plus p.parent).2

theorem scrubSparse : (a.scrub y r).shelf.Sparse := by
  have on : ParityFinite.Support a.shelf.axes a.shelf.M := by
    intro i j nz
    obtain ⟨x,z⟩ := v.sparse.2 i j nz
    exact ⟨List.mem_append_left _ x,List.mem_append_right _ z⟩
  refine ⟨v.sparse.1,?_⟩
  intro i j nz
  obtain ⟨m,n⟩ := ParityFinite.one on (a.clearOp y r) _ _ nz
  obtain ⟨x,z,_⟩ := scrubFront p v o _ _ nz
  exact ⟨(List.mem_append.mp m).resolve_right (fun q => by rw [o.2 i q] at x; contradiction),
         (List.mem_append.mp n).resolve_left (fun q => by rw [o.1 j q] at z; contradiction)⟩

theorem scrubCleared : ¬ Touch (a.scrub y r).shelf.M r y := by
  intro z
  have edge : Touch a.shelf.M r (a.s.entry y) := v.links _ _ p.plus p.parent
  obtain ⟨opp,q⟩ := outgoing (i:=y) (s:=a.s) (o.front v.sparse) edge
  have nz := (aimed (s:=a.s) (scrubFront p v o) opp z).2
  change perform a.shelf.M (a.clearOp y r) _ _ ≠ 0 at nz
  cases h : a.s.g.pos (a.s.entry y) <;>
    simp only [create,incoming,h,Bool.false_eq_true,↓reduceIte,clearOp,perform] at nz q
  · exact nz (clears a.shelf.M (a.clearOp y r) q)
  exact nz (clears (turn a.shelf.M) (a.clearOp y r) q)

theorem scrubGrounded {R : Type} {A : R → Nat → F} {rs : List R} {xs : List Nat}
    (g : a.shelf.Grounded A rs xs)
    (bud : a.s.entry y ∈ a.shelf.D ∨ a.s.entry y ∈ a.shelf.E) :
    (a.scrub y r).shelf.Grounded A rs xs := by
  refine ⟨g.part,g.real,?_,scrubSparse p v o⟩
  have nd : a.shelf.E.Nodup := (List.nodup_append.mp (List.nodup_append.mp v.sparse.1).2.1).2.1
  refine ParityInsertFlow.project g.table nd (a.clearOp y r) ⟨scrubDifferent p v,?_⟩
  rcases bud with m|m
  · have h := o.1 _ (List.mem_append_right _ m)
    simpa [clearOp,create,h] using m
  have h := o.2 _ (List.mem_append_right _ m)
  simpa [clearOp,create,h] using m

variable [Std.IsLinearOrder P] [OrderedAdd P]

omit o

omit [OrderedAdd P] in
theorem positive : 0 < a.s.g.h r + a.s.g.h y := by
  have ext := scrubOuter p v
  have le : 0 ≤ a.s.g.h r+a.s.g.h y := by
    rcases p.hit with nz|nz
    · exact v.dual _ _ ext nz
    rw [AddCommMonoid.add_comm];exact v.dual _ _ (Ne.symm ext) nz
  have ne : a.s.g.h r+a.s.g.h y≠0 := fun b =>
    p.calm _ _ (v.book.parent _ _ p.plus p.parent).1 p.plus ext b p.hit
  grind only

theorem gap : a.s.g.h (a.s.entry y) < a.s.g.h y := by
  have old : a.s.g.h r + a.s.g.h (a.s.entry y) = 0 :=
    (v.book.parent _ _ p.plus p.parent).2.2.2
  have up := positive p v
  grind only

theorem changed (ext : Outside a.s.g i j)
    (chg : (a.scrub y r).shelf.M i j ≠ a.shelf.M i j) :
    0 < a.s.g.h i + a.s.g.h j := by
  have up := gap p v
  have same : a.s.g.block (a.s.entry y) = a.s.g.block y := (v.book.entrance p.plus p.parent).2
  rcases scrubDiff chg with ⟨rfl,m⟩|⟨rfl,m⟩
  · have old := v.dual _ _ (fun e=>ext (e.trans same)) m
    grind only
  have old := v.dual _ _ (fun e=>ext (same.symm.trans e)) m
  grind only

theorem fixed (ext : Outside a.s.g i j)
    (tie : a.s.g.h i + a.s.g.h j = 0) :
    (a.scrub y r).shelf.M i j = a.shelf.M i j := by
  apply Classical.byContradiction
  intro no
  have := changed p v ext no
  grind only

theorem contact (ext : Outside a.s.g i j)
    (tie : a.s.g.h i + a.s.g.h j = 0) :
    Touch (a.scrub y r).shelf.M i j ↔ Touch a.shelf.M i j := by
  have eq := fixed p v (Ne.symm ext) ((AddCommMonoid.add_comm _ _).trans tie)
  unfold Touch
  rw [fixed p v ext tie,eq]

theorem feasible : Feasible (a.scrub y r).s.g (a.scrub y r).shelf.M := by
  intro i j out nz
  change Outside a.s.g i j at out
  change 0 ≤ a.s.g.h i + a.s.g.h j
  by_cases ok : (a.scrub y r).shelf.M i j = a.shelf.M i j
  · exact v.dual _ _ out (ok ▸ nz)
  have := changed p v out ok
  grind only

theorem links : (a.scrub y r).s.Links (a.scrub y r).shelf.M := by
  intro x z mx pr
  have m : a.s.g.role x = .plus := mx
  have e : a.s.prev (a.s.g.block x) = some z := pr
  obtain ⟨_,lt,_,tie⟩ := v.book.parent _ _ m e
  have ext : Outside a.s.g z (a.s.entry x) := by
    intro eq
    rw [eq,Book.entry,(v.book.entrance m e).2] at lt
    exact Nat.lt_irrefl _ lt
  exact (contact p v ext tie).mpr (v.links _ _ m e)

theorem quiet : (a.scrub y r).s.Calm (a.scrub y r).shelf.M :=
  fun i j mi mj ext tie edge=>p.calm i j mi mj ext tie ((contact p v ext tie).mp edge)

include o
theorem ready : (a.scrub y r).LiveState sc :=
  ⟨scrubSparse p v o,v.book,links p v,v.bound,
    Book.Calm.protectedSide v.book (quiet p v),feasible p v,v.active,v.idle⟩

#print axioms scrubGrounded
#print axioms scrubCleared
#print axioms fixed
#print axioms ready
end Eager
end ForestLine.Executable.Desk
