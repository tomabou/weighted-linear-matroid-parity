import ForestTransport
import FiveGraft

/-!
Ordinary and immediate contractions: discharge the parent-erasure
condition of ForestAfter using the actual normalized matrix operations
ParityInsert.create, FiveGraft.column, and FiveGraft.row.

Use row-parent coordinates; the row/column reversed case starts with
the transposed matrix (ParityInsert.transpose). The mask includes every
still-sending endpoint of the new unit, not its fresh bud. Any interleaving
of later grafts on disjoint (as yet undiscovered) targets is allowed.
-/
namespace ForestErasure
open Lean.Grind ParityCode ParityPrice ParityProjection ForestTransport
variable {F V K D W P : Type} [Field F] [DecidableEq W]
  {M N : W → W → F} {mask : W → Bool} {r g t d j : W}

def merge (A : W → W → F) (U : W → Bool) (r g t d : W) :=
  ParityInsert.create false U U A r g t d

theorem clear (pivot : M r g ≠ 0) (out : mask r = false)
    (fresh : mask d = false) (rt : r ≠ t) (inside : mask j = true) :
    merge M mask r g t d r j = 0 := by
  have jd : j ≠ d := by intro e; rw [e,fresh] at inside; contradiction
  simp only [merge,ParityInsert.create,Bool.false_eq_true,↓reduceIte,
    ParityInsert.border,ite_eq_right rt,ite_eq_right jd,ParityInsert.alpha,ParityInsert.external,
    out,inside,Field.div_eq_mul_inv]
  have := Field.mul_inv_cancel pivot
  grind

theorem reversed (pivot : M g r ≠ 0) (out : mask r = false)
    (fresh : mask d = false) (rt : r ≠ t) (inside : mask j = true) :
    ParityInsert.create true mask mask M r g d t j r = 0 := by
  rw [ParityInsert.transpose]
  exact clear (M := turn M) pivot out fresh rt inside

/-- The new targets of every later column (respectively row) graft
exclude the merged unit (respectively the parent). The opposite
coordinates, including the donor entries, can change freely. -/
inductive Grafts (r : W) (U : W → Bool) : (W → W → F) → (W → W → F) → Prop where
  | done (A) : Grafts r U A A
  | column {A Z} (p : FiveGraft.Block W)
      (b : FiveGraft.BT2 A p)
      (other : ∀ i, U i = true → p.mask i = false)
      (next : Grafts r U (FiveGraft.column A p) Z) : Grafts r U A Z
  | row {A Z} (p : FiveGraft.Block W)
      (b : FiveGraft.BT2 (turn A) p)
      (other : p.mask r = false)
      (next : Grafts r U (FiveGraft.row A p) Z) : Grafts r U A Z

theorem stable (tr : Grafts r mask M N) (inside : mask j = true) :
    N r j = M r j := by
  induction tr with
  | done => rfl
  | column p b other _ ih =>
    rw [ih,FiveGraft.column_eq b,ParityBud.repair,other j inside]
    rfl
  | row p b other _ ih =>
    rw [ih,FiveGraft.row_eq b,turn,ParityBud.repair,other]
    rfl

/-- A side map is needed since the matrix is a total function, including
positions that are not in the current exchange rectangle. -/
def adjacent (A : W → W → F) (side : W → Bool) (axis : V → W) (x y : V) :=
  (side (axis x) = true ∧ side (axis y) = false ∧ A (axis x) (axis y) ≠ 0) ∨
  (side (axis y) = true ∧ side (axis x) = false ∧ A (axis y) (axis x) ≠ 0)

variable {s : Forest V K D} {axis : V → W} {side : W → Bool}
  {a x y u v : V} {H : K}

structure Edit (s : Forest V K D) (H : K) (a : V) (axis : V → W) (side : W → Bool)
    (M N : W → W → F) (mask : W → Bool) (g t d : W) : Prop where
  parent : s.parent H = some a
  row : side (axis a) = true
  inside : ∀ z, s.unit z = H → mask (axis z) = true
  out : mask (axis a) = false
  fresh : mask d = false
  apart : axis a ≠ t
  pivot : M (axis a) g ≠ 0
  grafts : Grafts (axis a) mask (merge M mask (axis a) g t d) N

variable (e : Edit s H a axis side M N mask g t d)
include e

theorem erased {z : V} (hz : s.unit z = H) :
    ¬adjacent N side axis z a ∧ ¬adjacent N side axis a z := by
  have h := e.inside z hz
  have zero := (stable e.grafts h).trans (clear e.pivot e.out e.fresh e.apart h)
  simp [adjacent,e.row,zero]

variable [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P]
    [OrderedAdd P] {sc : Scalars P} {price : V → Lex P} {offset : P}

theorem ordinary (h : s.Step sc price offset) (hu : s.unit u = H)
    (hv : s.unit v = H) (xy : s.unit x ≠ s.unit y)
    (eq : price x + price y = price u + price v) : ¬adjacent N side axis x y := by
  refine s.afterMerge h (hu.trans hv.symm) ?_ xy eq
  intro r hr z hz
  rw [hu,e.parent] at hr
  cases hr
  exact erased e (hz.trans hu)

theorem immediate (h : s.Step sc price offset) (hu : s.unit u = H)
    (xy : s.unit x ≠ s.unit y) (eq : price x + price y = price u + price a) :
    ¬adjacent N side axis x y := by
  have lt := s.prior _ _ e.parent
  have ne : s.unit u ≠ s.unit a := by intro he; rw [←he,hu] at lt; omega
  exact ForestAfter.immediate s.model (s.data h) ne (erased e hu) xy eq

#print axioms clear
#print axioms reversed
#print axioms stable
#print axioms erased
#print axioms ordinary
#print axioms immediate
end ForestErasure
