import StencilRepeat
import FiveStoreBudget

/-! In-place chronological rank append requires writable, non-overlapping
factor arrays, not merely the readable-shape relation used by reset.
The inequalities below hold for both the compact initial placement and
the placement returned by the existing reset code. Mutable count is in
register 9; 7 and 8 are caller-supplied vector pointers. -/
namespace StencilRankLayout
open Lean.Grind StencilPort StencilShape StencilFull
open RollCode (Tape)
open FiveStore (Store reset)
open TensorBlocks (Table)

variable {F : Type} [Field F] [DecidableEq F] {x y z u : Tape F} {s : Store F}
  {t : Table} {N w : Nat} {sh : TensorAVZ.Shape} {q e : Nat}

structure Ordered (t : Table) (N w : Nat) (x : Tape F) : Prop where
  base : x.ix (header t+1)+N*N≤x.ix (header t+2)
  left : x.ix (header t+2)+N≤x.ix (header t+3)
  right : x.ix (header t+3)+N≤x.ix 0
  factors : x.ix 0+N*w≤x.ix 3

structure Ready (t : Table) (s : Store F) (N w : Nat) (x : Tape F) : Prop
    extends Recyclable t s N w x where
  order : Ordered t N w x

structure Live (t : Table) (s : Store F) (N w : Nat) (x : Tape F) : Prop
    extends Ready t s N w x where
  count : x.ix 9=FiveStore.width s

omit [DecidableEq F] in
theorem restored (p : Recyclable t s N w x) (m : Materialized t s N x y)
    (f : StencilBanks.Fresh y z N w)
    (r : StencilPublish.Result z u (header t) N w (x.ix (header t+4)) (x.ix (header t+5))) :
    Ready t (reset s) N w u := by
  refine ⟨StencilRefresh.restored p m f r,⟨?_,?_,?_,?_⟩⟩
  · rw [r.base,r.left,f.base,←m.limit];exact f.left.start
  · rw [r.left,r.right];exact f.lr
  · rw [r.right,r.lowU];exact f.ru
  · rw [r.lowU,r.lowV];exact f.uv

structure Stay (t : Table) (N : Nat) (x y : Tape F) : Prop where
  alloc : x.ix 2≤y.ix 2
  keep : ∀ i, RollRoute.reserve t≤i → i<x.ix (header t+1) → y.mem i=x.mem i
  owners : y.ix (header t+4)=x.ix (header t+4) ∧ y.ix (header t+5)=x.ix (header t+5)
  high : ∀ i, x.ix (header t+5)+N≤i → y.ix i=x.ix i
  base : x.ix (header t+1)≤y.ix (header t+1)

omit [Field F] [DecidableEq F] in
theorem Stay.trans (r : Stay t N x y) (s : Stay t N y z) : Stay t N x z :=
  ⟨Nat.le_trans r.alloc s.alloc,
    fun i lo hi => (s.keep i lo (Nat.lt_of_lt_of_le hi r.base)).trans (r.keep i lo hi),
    ⟨s.owners.1.trans r.owners.1,s.owners.2.trans r.owners.2⟩,
    fun i hi => (s.high i (by rw [r.owners.2];exact hi)).trans (r.high i hi),
    Nat.le_trans r.base s.base⟩

theorem refresh (hn : 0<N) (p : Recyclable t s N w x) (m : Materialized t s N x y) :
    ∃ u, StencilCode.Runs (StencilRefresh.cmd t) y u (StencilRefresh.cost N w) ∧
      Ready t (reset s) N w u ∧ Stay t N x u := by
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
  have cut : x.ix (header t+1)<x.ix (header t+6) := (p.base 0 hn 0 hn).2.1 |>
    fun b => by simpa using b
  have := p.cacheEnd
  refine ⟨u,e.seq g,restored p m f r,by rw [r.free];omega,?_,⟨r.lptr,r.rptr⟩,?_,?_⟩
  · intro i l lt
    rw [r.mem,f.stable i (by omega) (by omega),m.stable i l (by omega)]
  · intro i hi
    exact (r.high _ hi).trans (keep i (by omega))
  · rw [r.base,f.base];omega

theorem recycle (a : RollKernel.Recipe sh q e) (hn : 0<N) (hu : w≤TensorAVZ.middle sh N)
    (p : Recyclable a.tab s N w x) :
    ∃ y, StencilCode.Runs (StencilRepeat.cmd a) x y (StencilRepeat.fee a N) ∧
      Ready a.tab (reset s) N w y ∧ Stay a.tab N x y := by
  obtain ⟨z,g,m⟩ := StencilFull.run a hn hu p.toEntry
  obtain ⟨y,h,r,e⟩ := refresh hn p m
  exact ⟨y,(g.seq h).mono (StencilRepeat.charged a hn p.narrow),r,e⟩

#print axioms restored
#print axioms refresh
#print axioms recycle
end StencilRankLayout
