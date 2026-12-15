import ForestClip
import ForestOldLinks
/-!
# Exact parent entries of an actual clip, in both orientations

A lost old exterior parent contact forces the two edges of the
mixed border term. The old contact of the newly created bud is
copied exactly, with no genericity condition on the field.
-/
namespace ForestLine.Executable.Shelf
open Lean.Grind ParityInsert ParityProjection
variable {F : Type} [Field F] {s : Shelf F} {d : Clip} {r i j : Nat}

theorem places (v : s.Sparse) (z : Touch s.M i j) :
    i ∈ s.axes ∧ j ∈ s.axes := by
  rcases z with z|z
  · have ⟨a,b⟩ := v.2 _ _ z
    exact ⟨List.mem_append_left _ a,List.mem_append_right _ b⟩
  · have ⟨a,b⟩ := v.2 _ _ z
    exact ⟨List.mem_append_right _ b,List.mem_append_left _ a⟩

omit [Field F] in
theorem freed (a : s.Fresh d) (m : i ∈ s.axes) : i ≠ d.tip ∧ i ≠ d.bud :=
  ⟨fun e => a.1 (e ▸ m),fun e => a.2.1 (e ▸ m)⟩

theorem parentBud (v : s.Sparse) (a : s.Fresh d) (stem : d.stem = some r)
    (out : d.inside r = false) (z : Touch s.M r d.gate) :
    Touch (s.applyClip d).M r d.bud := by
  have ht := (freed a (places v z).1).1
  rw [applyClip,stem]
  dsimp only
  rcases z with z|z
  · rw [ite_eq_left (v.2 _ _ z).1]
    left
    simpa only [prepare,create,Bool.false_eq_true,↓reduceIte,border,ite_eq_right ht,
      external,out] using z
  · have neg : r ∉ s.rows := fun m => noCross v m (v.2 _ _ z).2
    rw [ite_eq_right neg]
    right
    simpa only [prepare,create,↓reduceIte,border,ite_eq_right ht,
      external,out,Bool.false_eq_true,turn] using z

theorem sameExterior (a : s.Fresh d) (hi : i ∈ s.axes) (hj : j ∈ s.axes)
    (oi : d.inside i = false) (oj : d.inside j = false) :
    (s.applyClip d).M i j = s.M i j := by
  obtain ⟨it,ib⟩ := freed a hi
  obtain ⟨jt,jb⟩ := freed a hj
  rw [applyClip]
  cases d.stem with
  | none => rfl
  | some r =>
    dsimp only
    split
    · simp only [prepare,create,Bool.false_eq_true,↓reduceIte,border,ite_eq_right it,
        ite_eq_right jb,alpha,oj]
      grind
    · simp only [prepare,create,↓reduceIte,border,ite_eq_right ib,ite_eq_right jt,alpha,oi,
        Bool.false_eq_true]
      grind

theorem mixed (a : s.Fresh d) (hi : i ∈ s.axes) (hj : j ∈ s.axes)
    (oj : d.inside j = false)
    (bad : ¬ ((s.applyClip d).M i j = s.M i j ∧ (s.applyClip d).M j i = s.M j i)) :
    ∃ r, d.stem = some r ∧ d.inside i = true ∧ Touch s.M j d.gate ∧ Touch s.M r i := by
  have inside : d.inside i = true := by
    cases e : d.inside i with
    | true => rfl
    | false => exact False.elim (bad ⟨sameExterior a hi hj e oj,sameExterior a hj hi oj e⟩)
  cases st : d.stem with
  | none =>
    have eq : s.applyClip d = s := by rw [applyClip,st]
    exact False.elim (bad (by rw [eq]; exact ⟨rfl,rfl⟩))
  | some r =>
    refine ⟨r,rfl,inside,?_⟩
    apply Classical.byContradiction
    intro clean
    apply bad
    simp only [applyClip,st]
    split
    · exact fixedEntries (freed a hi) (freed a hj) oj clean
    · simp only [prepare,ParityInsert.transpose]
      have z := fixedEntries (M:=turn s.M) (p:=r) (g:=d.gate)
        (freed a hi) (freed a hj) oj (fun e => clean ⟨e.1.symm,e.2.symm⟩)
      exact z.symm

#print axioms places
#print axioms freed
#print axioms parentBud
#print axioms sameExterior
#print axioms mixed
end ForestLine.Executable.Shelf
