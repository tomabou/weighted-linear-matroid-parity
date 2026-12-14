import StencilShearAxis

/-! Link a physical singleton update to FiveStore.rows / FiveStore.cols.
The descriptor index remains live: its entries refer to selectors by
address, not to their previous owners. -/
namespace StencilShearPost
open Lean.Grind StencilPort StencilDirectory StencilRankLayout StencilShearPointer
  StencilModel StencilShearAxis StencilShearApply StencilRelink StencilIndexState
open StencilPullBank (side)
open StencilShearModel (transform Guard used)
open StencilShearScalar (Saved)
open RollCode (Tape)
open TensorBlocks (Table)
open FiveStore (Store)
open StencilFactors (arrays)

variable {F : Type} [Field F] {x y : Tape F} {s : Store F}
  {t : Table} {N w D d r i j k : Nat} {col axis : Bool}

def Persist (t : Table) (D : Nat) (x y : Tape F) :=
  ∀ j, j<7 ∨ j=9 ∨ (22≤j ∧ j<header t) ∨ D≤j → y.ix j=x.ix j

theorem pins (b : Buffer t s N w D x) (hi : i<N)
    (a : Result (layout t N w D x) col d i x y) : StencilQuiet.Pins t N x y := by
  have := b.live.free
  have := b.live.apart
  have := StencilQuiet.low t
  intro k h
  apply a.fixed _ (by unfold Saved;omega)
  cases col <;> simp [owner,layout] <;> omega

theorem retained (b : Buffer t s N w D x) (hi : i<N)
    (a : Result (layout t N w D x) col d i x y) : Persist t D x y := by
  have := b.live.free
  have := b.live.apart
  have := b.ptr
  have := StencilQuiet.low t
  intro k h
  apply a.fixed _ (by unfold Saved;omega)
  cases col <;> simp [owner,layout] <;> omega

theorem prefixMem (b : Buffer t s N w D x) (_hi : i<N)
    (a : Result (layout t N w D x) col d i x y) (pos : 0<k)
    (lt : k<x.ix (header t+2)) : y.mem k=x.mem k := by
  have := b.live.order.left
  have := b.live.order.right
  have := b.live.order.factors
  apply a.stable _ pos
  · cases col <;> simp [weight,layout] <;> omega
  intro l _
  cases col <;> simp [stream,layout,urow,vcell] <;> omega

theorem frame (b : Buffer t s N w D x) (hi : i<N)
    (a : Result (layout t N w D x) col d i x y) : Frame t N D x y := by
  have f := pins b hi a
  have := b.live.free
  have := b.ptr
  have := b.live.order.base
  have := StencilBufferIO.floor t
  exact ⟨Nat.le_of_eq (f _ (by omega)).symm,
    fun _ _ _ => prefixMem b hi a (by omega) (by omega),
    ⟨f _ (by omega),f _ (by omega)⟩,fun _ _ _ => f _ (by omega),
    Nat.le_of_eq (f _ (by omega)).symm⟩

theorem ownerPost (b : Buffer t s N w D x) (hd : d<N) (hi : i<N)
    (g : Guard s col d r i) (a : Result (layout t N w D x) col d i x y)
    (axis : Bool) (hj : j<N) :
    y.ix (owner (layout t N w D x) axis j)=encode (layout t N w D x) axis
      (src (side (transform s col d i (x.mem 2)) axis) j) := by
  rw [ownerChange]
  split
  next eq =>
    obtain ⟨rfl,rfl⟩ := eq
    rw [a.pointer,ownerAt b.live _ _ hd]
    simp [src,g.source]
  next ne =>
    have := owner_low b.directory.built axis j
    rw [a.fixed _ (by unfold Saved;omega) (fun e => ne (ownerUnique b.live hi hj e))]
    exact ownerAt b.live _ _ hj

theorem weightPost (b : Buffer t s N w D x) (hi : i<N)
    (a : Result (layout t N w D x) col d i x y) (axis : Bool) (hj : j<N) :
    Stored t x (weight (layout t N w D x) axis j) (wt (side s axis) j) ∧
    y.mem (weight (layout t N w D x) axis j)=wt (side (transform s col d i (x.mem 2)) axis) j := by
  have old := weightAt b.live axis D hj
  refine ⟨old,?_⟩
  rw [weightChange]
  split
  next eq =>
    obtain ⟨rfl,rfl⟩ := eq
    rw [a.coeff,old.2.2]
  next ne =>
    have := weight_low b.directory.built axis j
    have loc (l : Nat) : weight (layout t N w D x) axis j<stream (layout t N w D x) col i l := by
      have := b.live.order.left
      have := b.live.order.right
      have := b.live.order.factors
      cases col <;> cases axis <;> simp [weight,stream,layout,urow,vcell] <;> omega
    rw [a.stable _ (by omega) (fun e => ne (weightUnique b.live hi hj e))
      (fun l _ => Nat.ne_of_lt (loc l))]
    exact old.2.2

theorem valuesPost (b : Buffer t s N w D x) (hd : d<N) (hi : i<N)
    (a : Result (layout t N w D x) col d i x y) (axis : Bool) (hj : j<N) (hk : k<w) :
    y.mem (stream (layout t N w D x) axis j k)=values (transform s col d i (x.mem 2)) axis j k := by
  rw [valueChange]
  split
  next eq =>
    obtain ⟨rfl,rfl⟩ := eq
    rw [a.values _ hk,valuesAt b.live _ _ hi hk,valuesAt b.live _ _ hd hk]
  next ne =>
    have := stream_low b.directory.built axis j k
    have loc : weight (layout t N w D x) col i<stream (layout t N w D x) axis j k := by
      have := b.live.order.left
      have := b.live.order.right
      have := b.live.order.factors
      cases col <;> cases axis <;> simp [weight,stream,layout,urow,vcell] <;> omega
    rw [a.stable _ (by omega) (Nat.ne_of_gt loc)
      (fun _ hl e => ne (streamUnique b.live hi hj hl hk e))]
    exact valuesAt b.live _ _ hj hk

theorem live (b : Buffer t s N w D x) (hd : d<N) (hi : i<N)
    (g : Guard s col d r i) (a : Result (layout t N w D x) col d i x y) :
    Live t (transform s col d i (x.mem 2)) N w y := by
  let z := transform s col d i (x.mem 2)
  have l := b.live
  have := l.free
  have f := pins b hi a
  have size : FiveStore.width z=FiveStore.width s := used _ _ _ _ _
  have base : z.base=s.base := by cases col <;> rfl
  have bound (axis : Bool) (j : Nat) (hj : j<N) : src (side z axis) j<N := by
    unfold z
    rw [ownerChange];split
    · exact hd
    exact srcAt l axis hj
  have coeff (axis : Bool) (j : Nat) (hj : j<N) :
      Stored t y (weight (layout t N w D x) axis j) (wt (side z axis) j) := by
    obtain ⟨old,value⟩ := weightPost b hi a axis hj
    exact ⟨old.1,by rw [f _ (by omega)];exact old.2.1,value⟩
  have factors : RollRowSetup.Entry t N N w N (arrays z) y := by
    refine ⟨(f _ (by omega)).trans l.factors.dim,(f _ (by omega)).trans l.factors.rows,
      (f _ (by omega)).trans l.factors.inner,(f _ (by omega)).trans l.factors.cols,
      by rw [f _ (by omega)];exact l.factors.reserve,
      by rw [f _ (by omega)];exact l.factors.leftLo,by rw [f _ (by omega)];exact l.factors.rightLo,
      ?_,?_,?_,?_⟩
    · rw [f _ (by omega),f _ (by omega)];exact l.factors.leftSpace
    · rw [f _ (by omega),f _ (by omega)];exact l.factors.rightSpace
    · intro j hj k hk
      rw [f 0 (by omega)]
      exact valuesPost b hd hi a false hj hk
    intro k hk j hj
    rw [f 3 (by omega)]
    exact valuesPost b hd hi a true hj hk
  change Live t z N w y
  refine ⟨⟨⟨⟨factors,by rw [size];exact l.fit,(f _ (by omega)).trans l.dim,
    by rw [f _ (by omega)];exact l.lptr,by rw [f _ (by omega)];exact l.rptr,bound false,
    bound true,?_,?_,?_,?_,?_,by rw [f _ (by omega)];exact l.cacheStart,?_⟩,
    (f _ (by omega)).trans l.width,by rw [f _ (by omega)];exact l.free,?_,
    l.positive,l.narrow⟩,⟨?_,?_,?_,?_⟩⟩,(f _ (by omega)).trans (l.count.trans size.symm)⟩
  · intro j hj
    rw [f (header t+4) (by omega),f (header t+1) (by omega)]
    exact ownerPost b hd hi g a false hj
  · intro j hj
    rw [f (header t+5) (by omega),f (header t+6) (by omega)]
    exact ownerPost b hd hi g a true hj
  · intro j hj
    rw [f _ (by omega)];exact coeff false j hj
  · intro j hj
    rw [f _ (by omega)];exact coeff true j hj
  · intro j hj k hk
    have := RollLayer.address hj hk
    have := l.order.base
    have := StencilBufferIO.floor t
    have old := l.base j hj k hk
    have := old.1
    unfold Stored
    rw [f _ (by omega),f _ (by omega),base]
    exact ⟨old.1,old.2.1,(prefixMem b hi a (by omega) (by omega)).trans old.2.2⟩
  · rw [f _ (by omega),f _ (by omega)];exact l.cacheEnd
  · rw [f _ (by omega),f _ (by omega)];exact l.apart
  · rw [f _ (by omega),f _ (by omega)];exact l.order.base
  · rw [f _ (by omega),f _ (by omega)];exact l.order.left
  · rw [f _ (by omega),f _ (by omega)];exact l.order.right
  rw [f _ (by omega),f _ (by omega)];exact l.order.factors

theorem buffer (b : Buffer t s N w D x) (hd : d<N) (hi : i<N)
    (g : Guard s col d r i) (a : Result (layout t N w D x) col d i x y) :
    Buffer t (transform s col d i (x.mem 2)) N w D y :=
  ⟨live b hd hi g a,StencilQuiet.indexed (pins b hi a) b.live b.directory,
    by rw [(frame b hi a).owners.2];exact b.ptr,by rw [used];exact b.small⟩

#print axioms live
#print axioms buffer
end StencilShearPost
