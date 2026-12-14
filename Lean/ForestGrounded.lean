import ForestDeskState

/-!
# Arbitrary fixed ground matrix and exact oriented dummy lists

The real matrix can be the row-normalized input or any sheared,
padded one. The invariant is about the specific stored inverse K,
not merely the existence of a representation.
-/
namespace ForestLine.Executable.Shelf
open Lean.Grind ParityCode ParityBridge ParityLayout ParityBud
variable {R F : Type} [Field F] {s : Shelf F} {e : Clip}
  {A : R → Nat → F} {rs : List R} {xs : List Nat} {ds : Pairs Nat}

structure Grounded (s : Shelf F) (A : R → Nat → F) (rs : List R) (xs : List Nat) : Prop where
  part : xs.Perm (s.B ++ s.N)
  real : Basis A rs s.B
  table : ParityBridge.Represents A rs s.B s.N s.D s.E s.M s.K
  sparse : s.Sparse

def Layout (s : Shelf F) (ds : Pairs Nat) := s.D = dr ds ∧ s.E = dc ds

def inserted (s : Shelf F) (e : Clip) (ds : Pairs Nat) :=
  match e.stem with
  | none => ds
  | some r => (if r ∈ s.rows then (e.tip,e.bud) else (e.bud,e.tip)) :: ds

theorem represented (v : ParityBridge.Represents A rs s.B s.N s.D s.E s.M s.K)
    (fresh : s.Fresh e) :
    let b := s.applyClip e
    ParityBridge.Represents A rs b.B b.N b.D b.E b.M b.K := by
  obtain ⟨ht,hb,_⟩ := fresh
  rw [axes,List.mem_append,_root_.not_or] at ht hb
  unfold applyClip
  cases e.stem with
  | none => exact v
  | some =>
    dsimp only
    split
    · exact ParityInsert.create_ok v ht.1 hb.2 false _ _ _ _
    exact ParityInsert.create_ok v hb.1 ht.2 true _ _ _ _

theorem Grounded.extend (v : s.Grounded A rs xs) (fresh : s.Fresh e) :
    (s.applyClip e).Grounded A rs xs := by
  refine ⟨?_,?_,represented v.table fresh,Shelf.sparse v.sparse fresh⟩
  · rw [(s.basis e).1,(s.basis e).2]; exact v.part
  rw [(s.basis e).1]; exact v.real

theorem Layout.extend (v : s.Layout ds) (e : Clip) :
    (s.applyClip e).Layout (s.inserted e ds) := by
  rw [inserted,applyClip]
  cases e.stem with
  | none => exact v
  | some r =>
    dsimp only
    split <;> exact ⟨congrArg (List.cons _) v.1,congrArg (List.cons _) v.2⟩

omit [Field F] in
theorem installed (s : Shelf F) (e : Clip) (ds : Pairs Nat) :
    (s.inserted e ds).length = ds.length + e.stem.toList.length := by
  unfold inserted; cases e.stem <;> rfl

omit [Field F] in
theorem Layout.order (v : s.Layout ds) :
    s.axes.Perm (s.B ++ s.N ++ ends ds) := by
  have p : s.axes.Perm (s.B ++ s.N ++ (s.D ++ s.E)) := grouping ..
  rw [v.1,v.2] at p
  exact p.trans ((split_dummy ds).append_left _)

theorem Grounded.distinct (v : s.Grounded A rs xs) (layout : s.Layout ds) :
    (xs ++ ends ds).Nodup := by
  have p := layout.order.trans (v.part.symm.append_right (ends ds))
  exact p.nodup_iff.mp v.sparse.1

#print axioms represented
#print axioms Grounded.extend
#print axioms Layout.extend
#print axioms installed
#print axioms Layout.order
#print axioms Grounded.distinct
end ForestLine.Executable.Shelf
