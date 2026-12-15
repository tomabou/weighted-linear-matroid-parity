import StencilSeed
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Create the mutable empty store *from* a real existing chart. The array
at the base is neither assumed to be an output image nor recomputed
by an uncharged function. The same WHILE zero-fill and identity-owner
code used by ordinary resets constructs all six auxiliary banks.
-/
namespace StencilFresh
open Lean.Grind StencilCode StencilStartup StencilSeed StencilPort StencilRankLayout
open RollCode (Tape)
open TensorBlocks (Table)
open FiveStore (Mat initial)
variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F}
  {w N A : Nat} {t : Table} {M : Mat F}

omit [DecidableEq F] in
theorem factors (c : Placed t N w A M x) (f : StencilBanks.Fresh x y N w)
    (r : StencilPublish.Result y z (header t) N w (header t+8+N) (header t+8+N+N)) :
    RollRowSetup.Entry t N N w N (StencilFactors.arrays (initial M)) z := by
  have := c.reserve
  have := RollRowRoute.floor t
  have := c.limit
  have := f.u.start
  have := f.v.start
  have := f.u.finish
  have := f.v.finish
  refine ⟨r.dim,r.rows,r.inner,r.cols,by rw [r.free];omega,by rw [r.lowU];omega,
    by rw [r.lowV];omega,by rw [r.lowU,r.free];omega,by rw [r.lowV,r.free];omega,?_,?_⟩
  · intro i hi j hj
    rw [r.mem,r.lowU,f.u.empty i hi j hj];rfl
  intro i hi j hj
  rw [r.mem,r.lowV,f.v.empty i hi j hj];rfl

omit [DecidableEq F] in
theorem ready (pos : 0<w) (narrow : w≤N) (c : Placed t N w A M x) (f : StencilBanks.Fresh x y N w)
    (r : StencilPublish.Result y z (header t) N w (header t+8+N) (header t+8+N+N)) :
    Ready t (initial M) N w z := by
  have := c.reserve
  have := RollRowRoute.floor t
  have := c.limit
  have := f.endPtr
  refine ⟨⟨⟨factors c f r,Nat.zero_le _,r.count,by rw [r.lptr];omega,
    by rw [r.rptr];omega,fun _ hi => hi,fun _ hi => hi,?_,?_,?_,?_,?_,
    by rw [r.cache];omega,by rw [r.cache,r.free];exact Nat.le_refl _⟩,
    r.width,by rw [r.lptr];omega,by rw [r.lptr,r.rptr];omega,pos,narrow⟩,?_,?_,?_,?_⟩
  · intro i hi
    rw [r.lptr,r.base];exact r.rowId i hi
  · intro j hj
    rw [r.rptr,r.cache];exact r.colId j hj
  · intro i hi
    have start := f.left.start
    have cap := f.left.finish
    rw [Nat.one_mul] at cap
    unfold Stored
    rw [r.left,r.cache,r.mem]
    refine ⟨by omega,by omega,?_⟩
    have eq := f.left.empty 0 (by decide) i hi
    rw [Nat.zero_mul,Nat.add_zero] at eq
    exact eq
  · intro j hj
    have start := f.right.start
    have cap := f.right.finish
    rw [Nat.one_mul] at cap
    unfold Stored
    rw [r.right,r.cache,r.mem]
    refine ⟨by omega,by omega,?_⟩
    have eq := f.right.empty 0 (by decide) j hj
    rw [Nat.zero_mul,Nat.add_zero] at eq
    exact eq
  · intro i hi j hj
    have lt := RollLayer.address hi hj
    unfold Stored
    rw [r.base,r.cache,r.mem,f.base,c.base]
    refine ⟨by omega,by omega,?_⟩
    rw [f.stable _ (by omega) (by omega)]
    exact c.data i hi j hj
  · rw [r.base,r.left,f.base,c.base,←c.limit];exact f.left.start
  · rw [r.left,r.right];exact f.lr
  · rw [r.right,r.lowU];exact f.ru
  rw [r.lowU,r.lowV];exact f.uv

def D (t : Table) (N : Nat) := header t+8+3*N

structure Result (t : Table) (N w A : Nat) (M : Mat F) (x y : Tape F) : Prop where
  live : Live t (initial M) N w y
  space : StencilInstall.Space t N w (D t N) y
  base : y.ix (header t+1)=A
  high : ∀ i, D t N≤i → y.ix i=x.ix i
  mem : ∀ i, 2≤i → i<A+N*N → y.mem i=x.mem i

theorem run (pos : 0<w) (narrow : w≤N) (c : Placed t N w A M x) :
    ∃ z, Runs (publish t) x z (StencilRefresh.cost N w+1) ∧ Result t N w A M x z := by
  have lo := (headroom t).1
  have hn := Nat.lt_of_lt_of_le pos narrow
  have lower := RollRowRoute.floor t
  have bound := c.reserve
  have limit := c.limit
  obtain ⟨y,e,f⟩ := StencilBanks.run (by omega) lo c.head.dim c.width hn pos
  have keep (k : Nat) (h : header t≤k) : y.ix k=x.ix k := f.high k (by omega)
  have h : StencilOwners.Header y (header t) N (header t+8+N) (header t+8+N+N) :=
    ⟨lo,c.head.left,c.head.apart,(keep _ (by omega)).trans c.head.dim,
      (keep _ (by omega)).trans c.head.lp,(keep _ (by omega)).trans c.head.rp⟩
  obtain ⟨z,g,r⟩ := StencilPublish.run h ((keep _ (by omega)).trans c.width)
  let u := act z (.set 9 0)
  have same : StencilRank.Same z u := by
    refine ⟨?_,fun _ _ _ => rfl⟩
    intro i hi
    simp [u,act,RollCode.setI,ParityMachine.put,show i≠9 by omega]
  have live : Live t (initial M) N w u :=
    ⟨StencilRank.same (ready pos narrow c f r) same rfl,rfl⟩
  have base : u.ix (header t+1)=A := by
    rw [same.fixed _ (by omega),r.base,f.base,c.base]
  have ptr : D t N=u.ix (header t+5)+N := by
    rw [same.fixed _ (by omega),r.rptr];unfold D;omega
  have site : StencilInstall.Space t N w (D t N) u := by
    refine ⟨⟨Nat.le_of_eq ptr.symm,by rw [base];have := c.room;unfold D;omega,Or.inr ?_⟩,
      by rw [same.fixed _ (by omega),r.lptr];omega,ptr⟩
    unfold StencilTickRead.After
    rw [same.fixed _ (by omega),same.fixed _ (by omega),r.lowV,r.cache]
    exact f.v.finish
  refine ⟨u,(e.seq g).seq (Runs.atom z (.set 9 0)),live,site,base,?_,?_⟩
  · intro i hi
    unfold D at hi
    exact (same.fixed _ (by omega)).trans ((r.high _ (by omega)).trans (keep _ (by omega)))
  intro i lower hi
  change z.mem i=_
  rw [r.mem,f.stable _ lower (by omega)]

#print axioms factors
#print axioms ready
#print axioms run
end StencilFresh
