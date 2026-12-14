import StencilIndexState
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Preservation lemmas for loading an index directory and reading a
matrix cell. Low scratch, the directory and the two writable ownership
banks have distinct footprints. -/
namespace StencilIndexLive
open Lean.Grind StencilDirectory StencilIndexState StencilRankLayout StencilPort
open RollCode (Tape)
open FiveStore (Store)
open TensorBlocks (Table)
variable {F : Type} {x y : Tape F} {t : Table} {N w D i j : Nat}

def keptAt (t : Table) (N : Nat) (x : Tape F) (k : Nat) :=
  k<7 ∨ k=9 ∨ (header t≤k ∧ k<header t+8) ∨
  (x.ix (header t+4)≤k ∧ k<x.ix (header t+4)+N) ∨
  (x.ix (header t+5)≤k ∧ k<x.ix (header t+5)+N)

structure Kept (t : Table) (N : Nat) (x y : Tape F) : Prop where
  fixed : ∀ i, keptAt t N x i → y.ix i=x.ix i
  mem : ∀ i, x.ix (header t+1)≤i → y.mem i=x.mem i

theorem Kept.layoutEq (k : Kept t N x y) :
    layout t N w D y=layout t N w D x := by
  simp only [layout]
  congr 1 <;> apply k.fixed <;> unfold keptAt <;> omega

theorem Kept.eligible (k : Kept t N x y) (h : Eligible t N w D x) : Eligible t N w D y := by
  unfold Eligible StencilTickRead.Apart StencilTickRead.After
  rw [k.fixed _ (by unfold keptAt;omega),k.fixed _ (by unfold keptAt;omega),
    k.fixed _ (by unfold keptAt;omega),k.fixed _ (by unfold keptAt;omega)]
  exact h

variable [Field F] {s : Store F}

theorem Kept.live (g : Kept t N x y) (p : Live t s N w x) : Live t s N w y := by
  have fx (i : Nat) (hi : i≤6 ∨ i=9 ∨ header t≤i ∧ i<header t+8) : y.ix i=x.ix i :=
    g.fixed i (by unfold keptAt;omega)
  have a := p.order.base
  have l := p.order.left
  have r := p.order.right
  have u := p.order.factors
  have val {i : Nat} {z : F} (h : Stored t x i z) (lo : x.ix (header t+1)≤i) :
      Stored t y i z :=
    ⟨h.1,by rw [fx _ (by omega)];exact h.2.1,(g.mem i lo).trans h.2.2⟩
  have f : RollRowSetup.Entry t N N w N (StencilFactors.arrays s) y := by
    refine ⟨(fx _ (by omega)).trans p.factors.dim,(fx _ (by omega)).trans p.factors.rows,
      (fx _ (by omega)).trans p.factors.inner,(fx _ (by omega)).trans p.factors.cols,
      by rw [fx _ (by omega)];exact p.factors.reserve,by rw [fx _ (by omega)];exact p.factors.leftLo,
      by rw [fx _ (by omega)];exact p.factors.rightLo,?_,?_,?_,?_⟩
    · rw [fx _ (by omega),fx _ (by omega)];exact p.factors.leftSpace
    · rw [fx _ (by omega),fx _ (by omega)];exact p.factors.rightSpace
    · intro i hi j hj
      rw [fx _ (by omega),g.mem _ (by omega)];exact p.factors.left i hi j hj
    intro i hi j hj
    rw [fx _ (by omega),g.mem _ (by omega)];exact p.factors.right i hi j hj
  have o : Ordered t N w y := by
    constructor <;> rw [fx _ (by omega),fx _ (by omega)] <;> assumption
  refine ⟨⟨⟨⟨f,p.fit,(fx _ (by omega)).trans p.dim,by rw [fx _ (by omega)];exact p.lptr,
    by rw [fx _ (by omega)];exact p.rptr,p.left,p.right,?_,?_,?_,?_,?_,
    by rw [fx _ (by omega)];exact p.cacheStart,?_⟩,
    (fx _ (by omega)).trans p.width,by rw [fx _ (by omega)];exact p.free,?_,
    p.positive,p.narrow⟩,o⟩,(fx _ (by omega)).trans p.count⟩
  · intro i hi
    rw [fx (header t+4) (by omega),fx (header t+1) (by omega),g.fixed _ (by unfold keptAt;omega)]
    exact p.rows i hi
  · intro i hi
    rw [fx (header t+5) (by omega),fx (header t+6) (by omega),g.fixed _ (by unfold keptAt;omega)]
    exact p.cols i hi
  · intro i hi
    rw [fx _ (by omega)];exact val (p.leftCoeff i hi) (by omega)
  · intro j hj
    rw [fx _ (by omega)];exact val (p.rightCoeff j hj) (by omega)
  · intro i hi j hj
    rw [fx _ (by omega)];exact val (p.base i hi j hj) (by omega)
  · rw [fx _ (by omega),fx _ (by omega)];exact p.cacheEnd
  rw [fx _ (by omega),fx _ (by omega)];exact p.apart

theorem readLive (p : Live t s N w x) (h : Eligible t N w D x)
    (r : StencilRead.Output s i j x y) : Live t s N w y := by
  apply Kept.live _ p
  have := (headroom t).1
  have := p.free
  have := p.apart
  have := h.1
  have := h.2.1
  exact ⟨fun i hi => r.fixed i (by unfold keptAt at hi;omega),
    fun i hi => r.stable i (by omega)⟩

#print axioms Kept.live
#print axioms readLive
end StencilIndexLive
