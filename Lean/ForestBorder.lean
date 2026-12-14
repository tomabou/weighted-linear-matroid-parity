import ForestFinish

/-!
Complete support analysis of the normalized pivot. Both orientations
are treated via a symmetric support predicate. This file does not
assume a pre-existing result on the post-pivot graph.
-/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityInsert ParityProjection ForestErasure
variable {F X : Type} [Field F]
def Touch (M : X → X → F) (x y : X) := M x y ≠ 0 ∨ M y x ≠ 0

namespace Border
variable {M : X → X → F} {U : X → Bool} {r g t d i j : X}

inductive Contact (M : X → X → F) (U : X → Bool) (r g t d : X) : X → X → Prop where
  | real {x y} (nz : Touch M x y) : Contact M U r g t d x y
  | mix {x y} (outside : U x = false) (inside : U y = true)
      (xg : Touch M x g) (ry : Touch M r y) : Contact M U r g t d x y
  | tip {y} (inside : U y = true) (ry : Touch M r y) : Contact M U r g t d t y
  | bud {x} (outside : U x = false) (xg : Touch M x g) : Contact M U r g t d x d
  | pair : Contact M U r g t d t d

theorem back (c : Contact (turn M) U r g t d i j) : Contact M U r g t d i j := by
  cases c with
  | real nz => exact .real nz.symm
  | mix ho hi xg ry => exact .mix ho hi xg.symm ry.symm
  | tip hi ry => exact .tip hi ry.symm
  | bud ho xg => exact .bud ho xg.symm
  | pair => exact .pair

theorem copied (h : external U M g i ≠ 0) : U i = false ∧ M i g ≠ 0 := by
  cases e : U i <;> simp_all [external]

theorem scaled (h : alpha U M r g j ≠ 0) : U j = true ∧ M r j ≠ 0 := by
  cases e : U j <;> simp only [alpha,e,Bool.false_eq_true,↓reduceIte] at h
  · contradiction
  exact ⟨rfl,fun z => h (by rw [z,Field.div_eq_mul_inv]; grind)⟩

variable [DecidableEq X]
theorem classify (nz : create false U U M r g t d i j ≠ 0) :
    Contact M U r g t d i j := by
  by_cases hi : i = t
  · subst i
    by_cases hj : j = d
    · subst j; exact .pair
    simp only [create,Bool.false_eq_true,↓reduceIte,border,ite_eq_right hj] at nz
    exact .tip (scaled nz).1 (.inl (scaled nz).2)
  by_cases hj : j = d
  · subst j
    simp only [create,Bool.false_eq_true,↓reduceIte,border,ite_eq_right hi] at nz
    exact .bud (copied nz).1 (.inl (copied nz).2)
  by_cases old : M i j = 0
  · simp only [create,Bool.false_eq_true,↓reduceIte,border,ite_eq_right hi,ite_eq_right hj,old] at nz
    have a : alpha U M r g j ≠ 0 := fun e => nz (by rw [e]; grind)
    have b : external U M g i ≠ 0 := fun e => nz (by rw [e]; grind)
    exact .mix (copied b).1 (scaled a).1 (.inl (copied b).2) (.inl (scaled a).2)
  exact .real (.inl old)

theorem support (hi : i ≠ t) (hj : j ≠ d)
    (nz : create false U U M r g t d i j ≠ 0) :
    M i j ≠ 0 ∨ (M i g ≠ 0 ∧ M r j ≠ 0) := by
  by_cases old : M i j = 0
  · simp only [create,Bool.false_eq_true,↓reduceIte,border,ite_eq_right hi,ite_eq_right hj,old] at nz
    have a : alpha U M r g j ≠ 0 := fun e => nz (by rw [e]; grind)
    have b : external U M g i ≠ 0 := fun e => nz (by rw [e]; grind)
    exact .inr ⟨(copied b).2,(scaled a).2⟩
  exact .inl old

/-- The deleted gate cannot touch any real axis outside the new unit,
in either order. The no-row condition is automatic for a column gate. -/
theorem gate (piv : M r g ≠ 0) (ing : U g = true)
    (out : U i = false) (gg : M g i = 0)
    (it : i ≠ t) (id : i ≠ d) (gt : g ≠ t) (gd : g ≠ d) :
    ¬Touch (create false U U M r g t d) i g := by
  have a : create false U U M r g t d i g = 0 :=
    (clears_entry piv ing out it gd).1
  have b : create false U U M r g t d g i = 0 := by
    simp only [create,Bool.false_eq_true,↓reduceIte,border,ite_eq_right gt,ite_eq_right id,
      external,ing,gg]
    grind
  simp [Touch,a,b]

theorem touch (nz : Touch (create false U U M r g t d) i j) :
    Contact M U r g t d i j ∨ Contact M U r g t d j i :=
  nz.imp classify classify

theorem other (nz : Touch (create true U U M r g d t) i j) :
    Contact M U r g t d i j ∨ Contact M U r g t d j i := by
  rw [Touch,transpose,transpose] at nz
  exact nz.symm.imp (fun e => back (classify e)) (fun e => back (classify e))

theorem pair (M : X → X → F) (U : X → Bool) (r g t d : X) (rev : Bool) :
    create rev U U M r g t d t d ≠ 0 := by
  cases rev <;> exact ParityInsert.unit _ _ _ _ _
#print axioms back
#print axioms copied
#print axioms scaled
#print axioms classify
#print axioms support
#print axioms gate
#print axioms touch
#print axioms other
#print axioms pair

end Border
end ForestLine
