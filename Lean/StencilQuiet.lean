import StencilIndexState

/-! A common frame for descriptor queries and sparse ownership changes.
Temporary index registers 22...26 lie below the table-specific header.
Owners are mutable, but their addresses, labels and all aligned links
above the owner arrays are permanent between resets. -/
namespace StencilQuiet
open Lean.Grind StencilRankLayout StencilIndexState StencilDirectory StencilPort
open RollCode (Tape)
open FiveStore (Store)
open TensorBlocks (Table)

variable {F : Type} {x y z : Tape F} {t : Table} {N w D : Nat} {p : Layout}

theorem low (t : Table) : 27≤header t := by
  unfold header RollRowRoute.fence RollRowRoute.bank;omega

def Pins (t : Table) (N : Nat) (x y : Tape F) :=
  ∀ k, k<7 ∨ k=9 ∨ (header t≤k ∧ k<x.ix (header t+4)) ∨ x.ix (header t+5)+N≤k →
    y.ix k=x.ix k

def Fixed (k : Nat) := k<7 ∨ k=9 ∨ 27≤k
structure Hold (x y : Tape F) : Prop where
  fixed : ∀ k, Fixed k → y.ix k=x.ix k
  mem : ∀ k, 2≤k → k<x.ix 2 → y.mem k=x.mem k

theorem Hold.trans (a : Hold x y) (b : Hold y z) : Hold x z :=
  ⟨fun _ h => (b.fixed _ h).trans (a.fixed _ h),
    fun _ h1 h2 => (b.mem _ h1 (by rw [a.fixed _ (by unfold Fixed;decide)];exact h2)).trans
      (a.mem _ h1 h2)⟩

theorem relocate (d : Built p x) (a : p.D≤p.A) (v : p.D≤p.V) (c : p.D≤p.C)
    (f : ∀ k, p.D≤k → y.ix k=x.ix k) : Built p y := by
  refine ⟨d.loD,d.loL,d.loR,d.loC,d.loU,d.loV,d.loA,d.loLeft,d.loRight,?_,?_,?_⟩
  · intro i hi
    have h := d.nodes i hi
    have lo : p.D≤desc p i := by unfold desc;omega
    exact ⟨(f _ (by omega)).trans h.u,(f _ (by omega)).trans h.lc,
      (f _ (by omega)).trans h.base,(f _ (by omega)).trans h.lp,
      (f _ (by omega)).trans h.rc,(f _ (by omega)).trans h.v,
      (f _ (by omega)).trans h.rp,(f _ (by omega)).trans h.quotient,
      (f _ (by omega)).trans h.remainder,(f _ (by omega)).trans h.cache⟩
  · intro k hk;exact (f _ (by omega)).trans (d.base k hk)
  intro k hk;exact (f _ (by omega)).trans (d.vertical k hk)

variable [Field F] {s a : Store F}

theorem Hold.pins (r : Hold x y) (l : Live t s N w x) : Pins t N x y := by
  have := low t
  have := l.rptr
  exact fun _ h => r.fixed _ (by unfold Fixed;omega)

theorem indexed (r : Pins t N x y) (l : Live t s N w x) (h : Indexed t N w D x) :
    Indexed t N w D y := by
  have top := l.free
  have sep := l.apart
  have l0 := h.labels.1
  have ed := h.eligible.1
  have ea := h.eligible.2.1
  have a0 := l.order.base
  have a1 := l.order.left
  have a2 := l.order.right
  have a3 := l.order.factors
  have hn := Nat.lt_of_lt_of_le l.positive l.narrow
  have ac : x.ix (header t+1)<x.ix (header t+6) := by
    simpa using (l.base 0 hn 0 hn).2.1
  have hdr (i : Nat) (hi : i≤7) : y.ix (header t+i)=x.ix (header t+i) :=
    r _ (by omega)
  have eq : layout t N w D y=layout t N w D x := by
    simp only [layout,hdr 1 (by decide),hdr 2 (by decide),hdr 3 (by decide),hdr 4 (by decide),
      hdr 5 (by decide),hdr 6 (by decide),r 0 (by omega),r 3 (by omega)]
  refine ⟨?_,⟨by rw [hdr 4 (by decide)];exact l0,fun _ hi => (r _ (by omega)).trans (h.labels.2 _ hi)⟩,?_⟩
  · unfold Eligible StencilTickRead.Apart StencilTickRead.After
    rw [hdr 5 (by decide),hdr 1 (by decide),hdr 6 (by decide),r 3 (by omega)]
    exact h.eligible
  rw [eq]
  exact relocate h.built (by simp only [layout];omega) (by simp only [layout];omega)
    (by simp only [layout];omega) (fun _ hi => r _ (by simp only [layout] at hi;omega))

structure Frame (t : Table) (N : Nat) (x y : Tape F) : Prop where
  fixed : Pins t N x y
  mem : ∀ k, 2≤k → k<x.ix 2 → (k<x.ix (header t+2) ∨ x.ix 0≤k) → y.mem k=x.mem k

theorem Frame.live (r : Frame t N x y) (l : Live t s N w x)
    (base : a.base=s.base) (uv : a.uv=s.uv)
    (left : ∀ i, i<N → StencilModel.src a.left i<N)
    (right : ∀ i, i<N → StencilModel.src a.right i<N)
    (rows : ∀ i, i<N → y.ix (x.ix (header t+4)+i)=x.ix (header t+1)+StencilModel.src a.left i*N)
    (cols : ∀ j, j<N → y.ix (x.ix (header t+5)+j)=x.ix (header t+6)+StencilModel.src a.right j)
    (lw : ∀ i, i<N → y.mem (x.ix (header t+2)+i)=StencilModel.wt a.left i)
    (rw' : ∀ i, i<N → y.mem (x.ix (header t+3)+i)=StencilModel.wt a.right i) :
    Live t a N w y := by
  have free := l.free
  have ce := l.cacheEnd
  have fl := RollRowRoute.floor t
  have f := r.fixed
  have ptr := l.lptr
  have head : y.ix (header t)=x.ix (header t) := f _ (by omega)
  have eq : StencilFactors.arrays a=StencilFactors.arrays s := by unfold StencilFactors.arrays;rw [uv]
  have size : FiveStore.width a=FiveStore.width s := by unfold FiveStore.width;rw [uv]
  have pf : RollRowSetup.Entry t N N w N (StencilFactors.arrays a) y := by
    rw [eq]
    refine ⟨(f _ (by omega)).trans l.factors.dim,(f _ (by omega)).trans l.factors.rows,
      (f _ (by omega)).trans l.factors.inner,(f _ (by omega)).trans l.factors.cols,
      by rw [f _ (by omega)];exact l.factors.reserve,
      by rw [f _ (by omega)];exact l.factors.leftLo,
      by rw [f _ (by omega)];exact l.factors.rightLo,?_,?_,?_,?_⟩
    · rw [f _ (by omega),f _ (by omega)];exact l.factors.leftSpace
    · rw [f _ (by omega),f _ (by omega)];exact l.factors.rightSpace
    · intro i hi j hj
      have := l.factors.leftLo
      have := l.factors.leftSpace
      have := RollLayer.address hi hj
      rw [f 0 (by omega),r.mem _ (by omega) (by omega) (by omega)]
      exact l.factors.left i hi j hj
    intro i hi j hj
    have := l.factors.rightLo
    have := l.factors.rightSpace
    have := l.order.factors
    have := RollLayer.address hi hj
    rw [f 3 (by omega),r.mem _ (by omega) (by omega) (by omega)]
    exact l.factors.right i hi j hj
  refine ⟨⟨⟨⟨pf,by rw [size];exact l.fit,head.trans l.dim,
    by rw [f _ (by omega)];exact l.lptr,by rw [f _ (by omega)];exact l.rptr,
    left,right,?_,?_,?_,?_,?_,by rw [f _ (by omega)];exact l.cacheStart,?_⟩,
    (f _ (by omega)).trans l.width,by rw [f _ (by omega)];exact l.free,?_,
    l.positive,l.narrow⟩,⟨?_,?_,?_,?_⟩⟩,(f _ (by omega)).trans (l.count.trans size.symm)⟩
  · intro i hi
    rw [f (header t+4) (by omega),f (header t+1) (by omega)]
    exact rows i hi
  · intro j hj
    rw [f (header t+5) (by omega),f (header t+6) (by omega)]
    exact cols j hj
  · intro i hi
    unfold Stored
    rw [f _ (by omega),f _ (by omega)]
    exact ⟨(l.leftCoeff i hi).1,(l.leftCoeff i hi).2.1,lw i hi⟩
  · intro i hi
    unfold Stored
    rw [f _ (by omega),f _ (by omega)]
    exact ⟨(l.rightCoeff i hi).1,(l.rightCoeff i hi).2.1,rw' i hi⟩
  · intro i hi j hj
    have := RollLayer.address hi hj
    have b := l.base i hi j hj
    have := l.order.base
    unfold Stored
    rw [f _ (by omega),f _ (by omega),base]
    exact ⟨b.1,b.2.1,(r.mem _ (Nat.le_trans fl b.1) (Nat.lt_of_lt_of_le b.2.1
      (Nat.le_trans (Nat.le_add_right _ _) ce)) (by omega)).trans b.2.2⟩
  · rw [f _ (by omega),f _ (by omega)];exact ce
  · rw [f _ (by omega),f _ (by omega)];exact l.apart
  · rw [f _ (by omega),f _ (by omega)];exact l.order.base
  · rw [f _ (by omega),f _ (by omega)];exact l.order.left
  · rw [f _ (by omega),f _ (by omega)];exact l.order.right
  rw [f _ (by omega),f _ (by omega)];exact l.order.factors

theorem Hold.live (r : Hold x y) (l : Live t s N w x) : Live t s N w y := by
  have sf : Frame t N x y := ⟨r.pins l,fun _ a b _ => r.mem _ a b⟩
  have := low t
  have := l.lptr
  have := l.rptr
  have := RollRowRoute.floor t
  have := l.cacheEnd
  apply sf.live l rfl rfl l.left l.right
  · intro i hi
    exact (r.fixed _ (by unfold Fixed;omega)).trans (l.rows i hi)
  · intro j hj
    exact (r.fixed _ (by unfold Fixed;omega)).trans (l.cols j hj)
  · intro i hi
    obtain ⟨a,b,c⟩ := l.leftCoeff i hi
    exact (r.mem _ (by omega) (by omega)).trans c
  intro i hi
  obtain ⟨a,b,c⟩ := l.rightCoeff i hi
  exact (r.mem _ (by omega) (by omega)).trans c

theorem Hold.indexed (r : Hold x y) (l : Live t s N w x) (h : Indexed t N w D x) :
    Indexed t N w D y := StencilQuiet.indexed (r.pins l) l h

#print axioms indexed
#print axioms Frame.live
#print axioms Hold.live
end StencilQuiet
