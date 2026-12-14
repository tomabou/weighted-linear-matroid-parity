import StencilShearApply

/-! Uniform interpretation of both selector banks and both (possibly
transposed) factor streams. Address uniqueness is proved from the
placement, not assumed as a separate alias oracle. -/
namespace StencilShearAxis
open Lean.Grind StencilPort StencilDirectory StencilRankLayout StencilShearPointer
  StencilModel
open StencilShearModel (transform factorLeft factorRight keepLeft keepRight)
open StencilPullBank (side)
open RollCode (Tape)
open TensorBlocks (Table)
open FiveStore (Store)
open StencilFactors (arrays)

variable {F : Type} [Field F] {x : Tape F} {s : Store F}
  {t : Table} {N w D d r i j k h : Nat} {col axis : Bool}

def encode (p : Layout) (axis : Bool) (i : Nat) := if axis then p.C+i else row p i
def values (s : Store F) (axis : Bool) (i k : Nat) :=
  if axis then arrays s (true,k,i) else arrays s (false,i,k)

theorem ownerAt (b : Live t s N w x) (axis : Bool) (D : Nat) (hi : i<N) :
    x.ix (owner (layout t N w D x) axis i)=
      encode (layout t N w D x) axis (src (side s axis) i) := by
  cases axis
  · exact b.rows _ hi
  exact b.cols _ hi

theorem weightAt (b : Live t s N w x) (axis : Bool) (D : Nat) (hi : i<N) :
    Stored t x (weight (layout t N w D x) axis i) (wt (side s axis) i) := by
  cases axis
  · exact b.leftCoeff _ hi
  exact b.rightCoeff _ hi

theorem valuesAt (b : Live t s N w x) (axis : Bool) (D : Nat) (hi : i<N) (hk : k<w) :
    x.mem (stream (layout t N w D x) axis i k)=values s axis i k := by
  cases axis
  · exact b.factors.left _ hi _ hk
  exact b.factors.right _ hk _ hi

theorem srcAt (b : Live t s N w x) (axis : Bool) (hi : i<N) :
    src (side s axis) i<N := by cases axis;exact b.left _ hi;exact b.right _ hi

theorem ownerUnique (b : Live t s N w x) (hi : i<N) (hj : j<N)
    (eq : owner (layout t N w D x) axis j=owner (layout t N w D x) col i) : axis=col ∧ j=i := by
  have := b.apart
  cases axis <;> cases col <;> simp [layout,owner] at * <;> omega

theorem weightUnique (b : Live t s N w x) (hi : i<N) (hj : j<N)
    (eq : weight (layout t N w D x) axis j=weight (layout t N w D x) col i) : axis=col ∧ j=i := by
  have := b.order.left
  cases axis <;> cases col <;> simp [layout,weight] at * <;> omega

theorem streamUnique (b : Live t s N w x) (hi : i<N) (hj : j<N) (hh : h<w) (hk : k<w)
    (eq : stream (layout t N w D x) axis j k=stream (layout t N w D x) col i h) :
    axis=col ∧ j=i := by
  by_cases a : axis=col
  · subst axis
    exact ⟨rfl,(StencilShearApply.unique col hj hi hk hh eq).1⟩
  have := b.order.factors
  have := RollLayer.address hi hh
  have := RollLayer.address hj hk
  cases axis <;> cases col <;> simp [layout,stream,vcell,urow] at a eq <;> omega

theorem ownerChange (s : Store F) (axis col : Bool) (d i j : Nat) (v : F) :
    src (side (transform s col d i v) axis) j =
      if axis=col ∧ j=i then d else src (side s axis) j := by
  cases axis <;> cases col <;> simp [transform,side,FiveStore.rows,FiveStore.cols,StencilShearModel.owner]

theorem weightChange (s : Store F) (axis col : Bool) (d i j : Nat) (v : F) :
    wt (side (transform s col d i v) axis) j =
      if axis=col ∧ j=i then wt (side s axis) i+v else wt (side s axis) j := by
  cases axis <;> cases col <;> simp [transform,side,FiveStore.rows,FiveStore.cols,StencilShearModel.weight]

theorem valueChange (s : Store F) (axis col : Bool) (d i j k : Nat) (v : F) :
    values (transform s col d i v) axis j k =
      if axis=col ∧ j=i then values s axis i k+v*values s axis d k else values s axis j k := by
  cases axis <;> cases col <;> simp [values,factorLeft,factorRight,keepLeft,keepRight]

#print axioms ownerUnique
#print axioms streamUnique
#print axioms valueChange
end StencilShearAxis
