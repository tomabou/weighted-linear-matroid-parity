import StencilRankAppend

/-! The in-place updates implement FiveStore.augment in exactly the
physical layout consumed by the next product or automatic reset. -/
namespace StencilRank
open Lean.Grind RollCode StencilRankLayout StencilRankWrite StencilPort
open FiveStore (Vec Store augment width)
open TensorBlocks (Table)

variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F} {u v : Vec F}
  {t : Table} {s a : Store F} {N w : Nat}

structure Same (x y : Tape F) : Prop where
  fixed : ∀ i, i<9 ∨ 22≤i → y.ix i=x.ix i
  old : ∀ i, 2≤i → i<x.ix 0 → y.mem i=x.mem i

omit [Field F] [DecidableEq F] in
theorem sameOrder (g : Same x y) (o : Ordered t N w x) : Ordered t N w y := by
  have := (headroom t).1
  refine ⟨?_,?_,?_,?_⟩
  · rw [g.fixed _ (by omega),g.fixed _ (by omega)];exact o.base
  · rw [g.fixed _ (by omega),g.fixed _ (by omega)];exact o.left
  · rw [g.fixed _ (by omega),g.fixed _ (by omega)];exact o.right
  · rw [g.fixed _ (by omega),g.fixed _ (by omega)];exact o.factors

omit [DecidableEq F] in
theorem keep (p : Ready t s N w x) (g : Same x y) : Stay t N x y := by
  have := (headroom t).1
  have := p.apart
  have := p.free
  have := p.order.base
  have := p.order.left
  have := p.order.right
  have := RollRowRoute.floor t
  exact ⟨Nat.le_of_eq (g.fixed _ (by omega)).symm,fun i l h => g.old i (by omega) (by omega),
    ⟨g.fixed _ (by omega),g.fixed _ (by omega)⟩,fun _ _ => g.fixed _ (by omega),
    Nat.le_of_eq (g.fixed _ (by omega)).symm⟩

omit [DecidableEq F] in
theorem change (p : Ready t s N w x) (g : Same x y)
    (base : a.base=s.base) (left : a.left=s.left) (right : a.right=s.right) (fit : width a≤w)
    (newU : ∀ i, i<N → ∀ j, j<w →
      y.mem (x.ix 0+i*w+j)=StencilFactors.arrays a (false,i,j))
    (newV : ∀ i, i<w → ∀ j, j<N →
      y.mem (x.ix 3+i*N+j)=StencilFactors.arrays a (true,i,j)) :
    Ready t a N w y := by
  have lo := (headroom t).1
  have oldB := p.order.base
  have oldL := p.order.left
  have oldR := p.order.right
  have floor := RollRowRoute.floor t
  have lptr := p.lptr
  have rptr := p.rptr
  have newValue {i : Nat} {u : F} (h : Stored t x i u) (hi : i<x.ix 0) :
      Stored t y i u := by
    exact ⟨h.1,by rw [g.fixed _ (by omega)];exact h.2.1,
      (g.old i (Nat.le_trans floor h.1) hi).trans h.2.2⟩
  have factors : RollRowSetup.Entry t N N w N (StencilFactors.arrays a) y := by
    refine ⟨(g.fixed _ (by omega)).trans p.factors.dim,(g.fixed _ (by omega)).trans p.factors.rows,
      (g.fixed _ (by omega)).trans p.factors.inner,(g.fixed _ (by omega)).trans p.factors.cols,
      by rw [g.fixed _ (by omega)];exact p.factors.reserve,
      by rw [g.fixed _ (by omega)];exact p.factors.leftLo,
      by rw [g.fixed _ (by omega)];exact p.factors.rightLo,?_,?_,?_,?_⟩
    · rw [g.fixed _ (by omega),g.fixed _ (by omega)];exact p.factors.leftSpace
    · rw [g.fixed _ (by omega),g.fixed _ (by omega)];exact p.factors.rightSpace
    · rw [g.fixed _ (by omega)];exact newU
    · rw [g.fixed _ (by omega)];exact newV
  refine ⟨⟨⟨factors,fit,(g.fixed _ (by omega)).trans p.dim,
    by rw [g.fixed _ (by omega)];exact lptr,by rw [g.fixed _ (by omega)];exact rptr,
    by rw [left];exact p.left,by rw [right];exact p.right,?_,?_,?_,?_,?_,
    by rw [g.fixed _ (by omega)];exact p.cacheStart,?_⟩,
    (g.fixed _ (by omega)).trans p.width,by rw [g.fixed _ (by omega)];exact p.free,?_,
    p.positive,p.narrow⟩,sameOrder g p.order⟩
  · intro i hi
    rw [left,g.fixed (header t+4) (by omega),g.fixed (header t+1) (by omega),g.fixed _ (by omega)]
    exact p.rows i hi
  · intro i hi
    rw [right,g.fixed (header t+5) (by omega),g.fixed (header t+6) (by omega),g.fixed _ (by omega)]
    exact p.cols i hi
  · intro i hi
    rw [left,g.fixed _ (by omega)]
    exact newValue (p.leftCoeff i hi) (by omega)
  · intro i hi
    rw [right,g.fixed _ (by omega)]
    exact newValue (p.rightCoeff i hi) (by omega)
  · intro i hi j hj
    have := RollLayer.address hi hj
    rw [base,g.fixed _ (by omega)]
    exact newValue (p.base i hi j hj) (by omega)
  · rw [g.fixed _ (by omega),g.fixed _ (by omega)];exact p.cacheEnd
  · rw [g.fixed _ (by omega),g.fixed _ (by omega)];exact p.apart

omit [DecidableEq F] in
theorem same (p : Ready t s N w x) (g : Same x y) (mem : y.mem=x.mem) :
    Ready t s N w y :=
  change p g rfl rfl rfl p.fit (by rw [mem];exact p.factors.left)
    (by rw [mem];exact p.factors.right)

omit [DecidableEq F] in
theorem updated (p : Live t s N w x) (lt : width s<w)
    (r : StencilRankAppend.Result x y u v N w (width s)) :
    Live t (augment s u v) N w y ∧ Stay t N x y := by
  have g : Same x y := ⟨fun _ _ => r.fixed _ (by omega),fun _ l h => r.old _ ⟨l,Or.inl h⟩⟩
  refine ⟨⟨change p.toReady g rfl rfl rfl lt ?_ ?_,r.count⟩,keep p.toReady g⟩
  · intro i hi j hj
    rw [r.left i hi j hj,p.factors.left i hi j hj]
    simp only [StencilFactors.arrays,StencilFactors.data,StencilFactors.append]
    split <;> rfl
  · intro i hi j hj
    rw [r.right i hi j hj,p.factors.right i hi j hj]
    simp only [StencilFactors.arrays,StencilFactors.data,StencilFactors.append]
    split <;> rfl

theorem append (p : Live t s N w x) (lt : width s<w) (args : Arguments x u v N w) :
    ∃ y, Runs StencilRankAppend.cmd x y (42*(N*w)) ∧
      Live t (augment s u v) N w y ∧ Stay t N x y := by
  have safe : Safe x u v N w (width s) :=
    ⟨args,p.factors.dim,p.factors.inner,p.count,lt,p.factors.leftLo,p.order.factors⟩
  obtain ⟨y,e,r⟩ := StencilRankAppend.run safe p.factors.rows
  exact ⟨y,e.mono (StencilRankAppend.charged (Nat.lt_of_lt_of_le p.positive p.narrow) lt),
    updated p lt r⟩

#print axioms change
#print axioms updated
#print axioms append
end StencilRank
