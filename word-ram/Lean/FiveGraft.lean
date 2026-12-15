import ParityInsertFlow

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! §6.1. Two literal one-entry pivots. Both axes have one fresh slot
(`none`), so no freshness or sentinel assumptions on the old labels
are needed. A pivot keeps the positions and exchanges the two labels.
All masks are expressed in column-bud coordinates. In the row-bud case
we transpose the input, use the transposed pivot rule twice and
transpose the result back. -/
namespace FiveGraft
open Lean.Grind ParityBud ParityProjection

variable {V F : Type} [Field F]

structure Block (V : Type) where
  t : V
  d : V
  r : V
  inside : V → Bool
  mask : V → Bool

/-- The tip lies inside, the old bud and the entering row outside.
The two zero rectangles are precisely the old BT2 conditions. -/
structure BT2 (M : V → V → F) (p : Block V) : Prop where
  tip : p.inside p.t = true
  bud : p.mask p.d = false
  donor : p.inside p.r = false
  c : M p.r p.d ≠ 0
  f : M p.t p.d ≠ 0
  inner : ∀ i, p.inside i = true → i ≠ p.t → M i p.d = 0
  outer : ∀ j, p.mask j = false → j ≠ p.d → M p.t j = 0

variable [DecidableEq V]

/-- IK Lemma 4.1, fixed slot convention. The new row belongs to
the former column, the new column to the former row. -/
def pivot (A : V → V → F) (x y i j : V) : F :=
  if i = x then
    if j = y then (A x y)⁻¹ else A x j / A x y
  else if j = y then -(A i y / A x y) else schur A x y i j

/-- In row-bud coordinates each actual pivot is taken before transposition. -/
def oriented (b : Bool) (A : V → V → F) (x y : V) :=
  if b then turn (pivot (turn A) y x) else pivot A x y

/-- The new column copies the old bud outside the block.
The new row copies the entrance on the block and the old bud. -/
def adjoin (M : V → V → F) (p : Block V) : Option V → Option V → F
  | some i, some j => M i j
  | some i, none => if p.inside i then 0 else M i p.d
  | none, some j => if p.mask j ∨ j = p.d then M p.r j else 0
  | none, none => M p.r p.d

def first (b : Bool) (M : V → V → F) (p : Block V) :=
  oriented b (adjoin M p) none none

def second (b : Bool) (M : V → V → F) (p : Block V) :=
  oriented b (first b M p) (some p.t) (some p.d)

def slot (k i : V) := if i = k then none else some i

/-- Drop the two old slots. The new tip and bud are moved into their
positions. No scalar normalization has been performed yet. -/
def raw (b : Bool) (M : V → V → F) (p : Block V) (i j : V) :=
  second b M p (slot p.t i) (slot p.d j)

def signed (b : Bool) (x : F) := if b then x else -x

def factor (b : Bool) (k : V) (c : F) (i : V) := if i = k then signed b c else 1

def normal (b : Bool) (M : V → V → F) (p : Block V) (i j : V) :=
  factor b p.t (M p.t p.d) i * raw b M p i j * factor b p.d (M p.r p.d) j

def column (M : V → V → F) (p : Block V) := normal false M p
def row (M : V → V → F) (p : Block V) := turn (normal true (turn M) p)

variable {M : V → V → F} {p : Block V} {i j : V} (b : Bool)

theorem off {A : V → V → F} {x y : V} (hi : i ≠ x) (hj : j ≠ y) :
    oriented b A x y i j = schur A x y i j := by
  cases b <;> simp [oriented,pivot,turn,schur,hi,hj,Field.div_eq_mul_inv] <;> grind

theorem corner (M : V → V → F) (p : Block V) :
    first b M p none none = (M p.r p.d)⁻¹ := by
  cases b <;> simp [first,oriented,pivot,turn,adjoin]

theorem old (M : V → V → F) (p : Block V) (i j : V) :
    first b M p (some i) (some j) = M i j -
      ((if p.mask j ∨ j = p.d then M p.r j else 0) / M p.r p.d) *
        (if p.inside i then 0 else M i p.d) := by
  rw [first,off b (by simp) (by simp)]
  rfl

theorem newCol (M : V → V → F) (p : Block V) (i : V) :
    first b M p (some i) none =
      signed b ((if p.inside i then 0 else M i p.d) / M p.r p.d) := by
  cases b <;> simp [first,oriented,pivot,turn,adjoin,signed]

theorem newRow (M : V → V → F) (p : Block V) (j : V) :
    first b M p none (some j) =
      -signed b ((if p.mask j ∨ j = p.d then M p.r j else 0) / M p.r p.d) := by
  cases b <;> simp [first,oriented,pivot,turn,adjoin,signed] <;> grind

theorem slot_ne (k i : V) : slot k i ≠ some k := by
  by_cases h : i=k <;> simp [slot,h]

theorem restriction (M : V → V → F) (p : Block V) (i j : V) :
    raw b M p i j = schur (first b M p) (some p.t) (some p.d) (slot p.t i) (slot p.d j) :=
  off b (slot_ne _ _) (slot_ne _ _)

variable (h : BT2 M p)
include h

theorem survives (j : V) :
    first b M p (some p.t) (some j) = M p.t j := by
  rw [old,if_pos h.tip]
  grind

theorem denominators :
    adjoin M p none none ≠ 0 ∧ first b M p (some p.t) (some p.d) ≠ 0 := by
  rw [survives b h]
  exact ⟨h.c,h.f⟩

theorem factors (i j : V) :
    factor b p.t (M p.t p.d) i ≠ 0 ∧ factor b p.d (M p.r p.d) j ≠ 0 := by
  have := h.c
  have := h.f
  unfold factor signed
  grind

omit [DecidableEq V] in
theorem external (hi : i ≠ p.t) :
    (if p.inside i then 0 else M i p.d) = M i p.d := by
  split
  · exact (h.inner _ (by assumption) hi).symm
  · rfl

theorem erased (hi : i ≠ p.t) :
    first b M p (some i) (some p.d) = 0 := by
  rw [old,external h hi,if_pos (.inr rfl),Field.div_eq_mul_inv,Field.mul_inv_cancel h.c]
  grind

theorem retain (hi : i ≠ p.t) (j : V) :
    raw b M p i j = first b M p (some i) (slot p.d j) := by
  rw [restriction,slot,if_neg hi,schur,erased b h hi]
  grind

theorem body (hi : i ≠ p.t) (hj : j ≠ p.d) :
    raw b M p i j = repair M p.r p.d p.mask i j := by
  rw [retain b h hi,slot,if_neg hj,old,external h hi]
  cases m : p.mask j <;> simp [m,hj,repair,schur,Field.div_eq_mul_inv] <;> grind

theorem bud (hi : i ≠ p.t) :
    raw b M p i p.d = signed b (M i p.d / M p.r p.d) := by
  rw [retain b h hi,slot,if_pos rfl,newCol,external h hi]

theorem joint : raw b M p p.t p.d = (M p.r p.d)⁻¹ := by
  rw [restriction,slot,slot,if_pos rfl,if_pos rfl,schur,corner,newCol,if_pos h.tip]
  simp only [signed,Field.div_eq_mul_inv]
  grind

theorem tip (hj : j ≠ p.d) : raw b M p p.t j =
    signed b (M p.t j / M p.t p.d - (if p.mask j then M p.r j else 0) / M p.r p.d) := by
  rw [restriction,slot,slot,if_pos rfl,if_neg hj,schur,newRow,newRow,survives b h,survives b h,
    if_pos (show p.mask p.d = true ∨ p.d = p.d from .inr rfl)]
  have := Field.mul_inv_cancel h.c
  simp only [hj,or_false,signed,Field.div_eq_mul_inv]
  grind

theorem normalized : normal b M p = repair M p.r p.d p.mask := by
  funext i j
  have := Field.mul_inv_cancel h.c
  have := Field.mul_inv_cancel h.f
  unfold normal factor
  by_cases hi : i = p.t
  · subst i
    rw [if_pos rfl]
    by_cases hj : j = p.d
    · subst j
      rw [if_pos rfl,joint b h,ParityBud.preserves_tip h.bud]
      unfold signed
      grind
    rw [if_neg hj,tip b h hj]
    cases m : p.mask j
    · have := h.outer _ m hj
      simp only [repair,m,Bool.false_eq_true,↓reduceIte,signed,Field.div_eq_mul_inv]
      grind
    · simp only [repair,m,↓reduceIte,schur,signed,Field.div_eq_mul_inv]
      grind
  rw [if_neg hi]
  by_cases hj : j = p.d
  · subst j
    rw [if_pos rfl,bud b h hi,ParityBud.preserves_tip h.bud]
    simp only [signed,Field.div_eq_mul_inv]
    grind
  rw [if_neg hj,body b h hi hj]
  grind

theorem column_eq : column M p = repair M p.r p.d p.mask := normalized false h

omit h in
theorem row_eq (ht : BT2 (turn M) p) :
    row M p = turn (repair (turn M) p.r p.d p.mask) :=
  congrArg turn (normalized true ht)

#print axioms off
#print axioms corner
#print axioms old
#print axioms newCol
#print axioms newRow
#print axioms slot_ne
#print axioms restriction
#print axioms survives
#print axioms denominators
#print axioms factors
#print axioms external
#print axioms erased
#print axioms retain
#print axioms body
#print axioms bud
#print axioms joint
#print axioms tip
#print axioms normalized
#print axioms column_eq
#print axioms row_eq
end FiveGraft
