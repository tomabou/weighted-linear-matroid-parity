import PortChartCell

/-! Layout and invariant for in-place pivot sweeps. The physical footprint excludes the immutable raw panel, price memory, and all unrelated index registers. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F]
variable {u : Input F P} {x y z : Ctrl F P} {i j k l r c a b : Nat}


structure Page (F : Type) where
  n : Nat
  base : Nat
  scratch : Nat
  row : Nat
  col : Nat
  M : Nat → Nat → F
  hr : row<n
  hc : col<n
  gap : scratch+7 ≤ base

variable {D : Page F} {b₀ : Ctrl F P}

def Page.addr (D : Page F) (i j : Nat) := D.base+i*D.n+j
def Page.next (D : Page F) (i j : Nat) := sweepEntry D.M D.row D.col i j
def Page.updated (D : Page F) (a b r c : Nat) :=
  if r ≠ D.row ∧ (r<a ∨ r=a ∧ c<b) then D.next r c else D.M r c

omit [Field F] in
theorem Page.low (D : Page F) (i j : Nat) : D.base ≤ D.addr i j := by unfold addr;omega

omit [Field F] in
theorem Page.high (D : Page F) (hi : i < D.n) (hj : j < D.n) :
    D.addr i j < D.base+D.n*D.n := by
  have h := Nat.mul_le_mul_right D.n (show i+1 ≤ D.n from hi)
  rw [Nat.succ_mul] at h
  unfold addr;omega

omit [Field F] in
theorem Page.injective (D : Page F) (hj : j<D.n) (hl : l<D.n)
    (e : D.addr i j = D.addr k l) : i=k ∧ j=l := by
  unfold addr at e
  have eq : i=k := by
    rcases Nat.lt_trichotomy i k with h|h|h
    · have t := Nat.mul_le_mul_right D.n (show i+1 ≤ k from h)
      rw [Nat.succ_mul] at t;omega
    · exact h
    · have t := Nat.mul_le_mul_right D.n (show k+1 ≤ i from h)
      rw [Nat.succ_mul] at t;omega
  subst k
  omega

structure Layout (D : Page F) (x : Ctrl F P) : Prop where
  zero : x.index 6 = D.scratch
  dim : x.index 37 = D.n
  base : x.index 38 = D.base
  row : x.index 60 = D.row
  col : x.index 61 = D.col
  rowHead : x.index 62 = D.addr D.row 0
  colHead : x.index 63 = D.addr 0 D.col
  pivot : x.index 64 = D.addr D.row D.col
  inv : x.index 65 = D.scratch+4
  factor : x.index 66 = D.scratch+5
  aux : x.index 67 = D.scratch+6

def Outside (D : Page F) (r : Nat) :=
  (r < D.scratch+4 ∨ D.scratch+7 ≤ r) ∧ (r < D.base ∨ D.base+D.n*D.n ≤ r)

structure Fixed (D : Page F) (b₀ x : Ctrl F P) : Prop where
  ix : ∀ i, i<68 ∨ 73≤i → x.index i=b₀.index i
  val : x.value=b₀.value
  result : x.result=b₀.result
  off : ∀ k, Outside D k → x.field k=b₀.field k
  zero : x.field D.scratch = 0
  inv : x.field (D.scratch+4) = (D.M D.row D.col)⁻¹

structure Progress (D : Page F) (b₀ x : Ctrl F P) (a b : Nat) : Prop where
  keep : Fixed D b₀ x
  row : x.index 68 = a
  main : x.index 69 = D.addr a b
  column : x.index 70 = D.addr a D.col + b
  matrix : ∀ i<D.n, ∀ j<D.n, x.field (D.addr i j) = D.updated a b i j

structure Inner (D : Page F) (b₀ x : Ctrl F P) (a b : Nat) : Prop where
  work : Progress D b₀ x a b
  rowPtr : x.index 71 = D.addr D.row b
  col : x.index 72=b
  factor : x.field (D.scratch+5) = PortChart.factor D.M D.row D.col a

omit [Field F] in
theorem Layout.keep (h : Layout D x) (e : ∀ i, i<68 ∨ 73≤i → y.index i=x.index i) :
    Layout D y :=
  ⟨(e _ (by decide)).trans h.zero,(e _ (by decide)).trans h.dim,(e _ (by decide)).trans h.base,
    (e _ (by decide)).trans h.row,(e _ (by decide)).trans h.col,(e _ (by decide)).trans h.rowHead,
    (e _ (by decide)).trans h.colHead,(e _ (by decide)).trans h.pivot,(e _ (by decide)).trans h.inv,
    (e _ (by decide)).trans h.factor,(e _ (by decide)).trans h.aux⟩

theorem Fixed.write (h : Fixed D b₀ x) {v : F} (w : Writes x y i (D.scratch+6) v)
    (safe : i=D.scratch+5 ∨ D.base ≤ i ∧ i<D.base+D.n*D.n) : Fixed D b₀ y := by
  have := D.gap
  refine ⟨fun a ha => (congrFun w.key a).trans (h.ix a ha),w.values.trans h.val,
    w.result.trans h.result,?_,?_,?_⟩
  · intro r hr
    have f := hr
    unfold Outside at f
    rw [w.away (by omega) (by omega),h.off r hr]
  · rw [w.away (by omega) (by omega),h.zero]
  · rw [w.away (by omega) (by omega),h.inv]

theorem Fixed.edit (h : Fixed D b₀ x)
    (e : ∀ i, i<68 ∨ 73≤i → y.index i=x.index i)
    (v : y.value=x.value) (r : y.result=x.result) (f : y.field=x.field) :
    Fixed D b₀ y :=
  ⟨fun i hi => (e i hi).trans (h.ix _ hi),v.trans h.val,r.trans h.result,
    fun i hi => (congrFun f i).trans (h.off _ hi),(congrFun f _).trans h.zero,(congrFun f _).trans h.inv⟩

theorem Inner.formula (h : Inner D b₀ x a b) (lay : Layout D b₀)
    (ha : a<D.n) (hb : b<D.n) : cellValue x =
    if a=D.row then D.M a b else D.next a b := by
  have p := h.work
  have s := lay.keep p.keep.ix
  have l := p.matrix a ha b hb
  have r := p.matrix D.row D.hr b hb
  rw [Page.updated,ite_eq_right (by omega)] at l r
  rw [cellValue,p.row,s.row,h.col,s.col]
  simp only [readF,p.main,l,s.factor,h.factor,h.rowPtr,r]
  unfold Page.next sweepEntry
  by_cases eq : a=D.row
  · rw [ite_eq_left eq,ite_eq_left eq]
  · rw [ite_eq_right eq,ite_eq_right eq]
    by_cases ne : b=D.col
    · rw [ite_eq_left ne,ite_eq_left (Or.inr ne)]
    · rw [ite_eq_right ne,ite_eq_right (show ¬(a=D.row ∨ b=D.col) by omega)]

theorem Inner.change (h : Inner D b₀ x a b) (lay : Layout D b₀)
    (ha : a<D.n) (hb : b<D.n) (w : Writes x y (D.addr a b) (D.scratch+6) (cellValue x)) :
    ∀ i<D.n, ∀ j<D.n, y.field (D.addr i j) = D.updated a (b+1) i j := by
  intro i hi j hj
  have := D.gap
  have := D.low i j
  rw [w.data _ (by omega)]
  split
  · rename_i e
    obtain ⟨rfl,rfl⟩ := D.injective hj hb e
    rw [h.formula lay ha hb,Page.updated]
    split <;> split <;> first | rfl | omega
  · rename_i e
    have ne : ¬(i=a ∧ j=b) := by rintro ⟨rfl,rfl⟩;exact e rfl
    rw [h.work.matrix i hi j hj,Page.updated,Page.updated]
    split <;> split <;> first | rfl | omega

end PortChart

