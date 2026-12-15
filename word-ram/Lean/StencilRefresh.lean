import StencilPublish

/-! All data and alias conditions at the next call site are consequences
of a real descriptor-initialization program. In particular, all owner
entries are reset, all capacity slots contain zero vectors, both factor
arrays have the original fixed stride, and no stale sparse coefficient
is carried forward. -/
namespace StencilRefresh
open Lean.Grind StencilCode StencilShape StencilFull StencilPort
open RollCode (Tape)
open FiveStore (Store reset)
open TensorBlocks (Table)

variable {F : Type} [Field F] [DecidableEq F]
  {x y z u : Tape F} {s : Store F} {t : Table} {N w : Nat}

def cmd (t : Table) := StencilBanks.cmd (header t) ;;ₜ StencilPublish.cmd (header t)
def cost (N w : Nat) := StencilBanks.fee N w + StencilPublish.fee N

omit [DecidableEq F] in
theorem factors (p : Recyclable t s N w x) (m : Materialized t s N x y)
    (f : StencilBanks.Fresh y z N w)
    (r : StencilPublish.Result z u (header t) N w (x.ix (header t+4)) (x.ix (header t+5))) :
    RollRowSetup.Entry t N N w N (StencilFactors.arrays (reset s)) u := by
  have low := Nat.le_trans p.factors.reserve m.start
  have := RollRowRoute.floor t
  have limit := m.limit
  have a := f.u.start
  have b := f.v.start
  have c := f.u.finish
  have d := f.v.finish
  refine ⟨r.dim,r.rows,r.inner,r.cols,by rw [r.free];omega,by rw [r.lowU];omega,
    by rw [r.lowV];omega,by rw [r.lowU,r.free];omega,by rw [r.lowV,r.free];omega,?_,?_⟩
  · intro i hi j hj
    rw [r.mem,r.lowU,f.u.empty i hi j hj]
    rfl
  · intro i hi j hj
    rw [r.mem,r.lowV,f.v.empty i hi j hj]
    rfl

omit [DecidableEq F] in
theorem restored (p : Recyclable t s N w x) (m : Materialized t s N x y)
    (f : StencilBanks.Fresh y z N w)
    (r : StencilPublish.Result z u (header t) N w (x.ix (header t+4)) (x.ix (header t+5))) :
    Recyclable t (reset s) N w u := by
  have low := Nat.le_trans p.factors.reserve m.start
  have floor := RollRowRoute.floor t
  have limit := m.limit
  have bound := f.endPtr
  refine ⟨⟨factors p m f r,Nat.zero_le _,r.count,by rw [r.lptr];exact p.lptr,
    by rw [r.rptr];exact p.rptr,fun _ hi => hi,fun _ hi => hi,?_,?_,?_,?_,?_,
    by rw [r.cache];omega,by rw [r.cache,r.free];exact Nat.le_refl _⟩,
    r.width,by rw [r.lptr];exact p.free,by rw [r.lptr,r.rptr];exact p.apart,p.positive,p.narrow⟩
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
    rw [r.base,r.cache,r.mem,f.base]
    refine ⟨by omega,by omega,?_⟩
    rw [f.stable _ (by omega) (by omega)]
    exact m.base i hi j hj

structure Result (t : Table) (s : Store F) (N w : Nat) (x u : Tape F) : Prop where
  entry : Recyclable t (reset s) N w u
  alloc : x.ix 2≤u.ix 2
  keep : ∀ i, RollRoute.reserve t≤i → i<x.ix (header t+6) → u.mem i=x.mem i
  owners : u.ix (header t+4)=x.ix (header t+4) ∧ u.ix (header t+5)=x.ix (header t+5)
  high : ∀ i, x.ix (header t+5)+N≤i → u.ix i=x.ix i

theorem run (hn : 0<N) (p : Recyclable t s N w x) (m : Materialized t s N x y) :
    ∃ u, Runs (cmd t) y u (cost N w) ∧ Result t s N w x u := by
  have lo := (headroom t).1
  have lower := RollRowRoute.floor t
  have low := p.factors.reserve
  have start := m.start
  have endPtr := m.limit
  have dim := (m.high _ (Nat.le_refl _)).trans p.dim
  have cap := (m.high _ (Nat.le_add_right _ _)).trans p.width
  obtain ⟨z,e,f⟩ := StencilBanks.run (by omega) lo dim cap hn p.positive
  have keep (i : Nat) (hi : header t≤i) : z.ix i=x.ix i :=
    (f.high i (by omega)).trans (m.high i hi)
  have h : StencilOwners.Header z (header t) N (x.ix (header t+4)) (x.ix (header t+5)) :=
    ⟨lo,p.free,p.apart,(keep _ (Nat.le_refl _)).trans p.dim,keep _ (by omega),keep _ (by omega)⟩
  obtain ⟨u,g,r⟩ := StencilPublish.run h ((keep _ (by omega)).trans p.width)
  have endBand := f.endPtr
  have above := p.free
  have sep := p.apart
  refine ⟨u,e.seq g,restored p m f r,by rw [r.free];omega,?_,⟨r.lptr,r.rptr⟩,?_⟩
  · intro i l lt
    have := p.cacheEnd
    rw [r.mem,f.stable i (by omega) (by omega),m.stable i l lt]
  · intro i hi
    exact (r.high _ hi).trans (keep i (by omega))

theorem charged (hn : 0<N) (hw : w≤N) : cost N w ≤ 130*N^2 := by
  have le := Nat.mul_le_mul_left N hw
  have pos := Nat.le_mul_of_pos_right N hn
  unfold cost StencilBanks.fee StencilClear.cost StencilPublish.fee StencilOwners.fee
  rw [Nat.mul_comm w N,Nat.one_mul,Nat.mul_add N,Nat.mul_add N,Nat.mul_add N,
    ←Nat.mul_assoc N N,Nat.pow_two]
  omega

#print axioms restored
#print axioms run
#print axioms charged
end StencilRefresh
