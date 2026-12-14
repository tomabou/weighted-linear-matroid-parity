import StencilBufferIO

/-!
A once-per-boot frontier jump may alter ix2, ordinary scratch, and caller
words strictly after both descriptor banks. No directory lookup takes
place in that transient state. The actual fixed reset programs reinstall
the directory and, crucially, put the *next* matrix base beyond the jump.
-/
namespace PortScanFlush
open Lean.Grind ParityMachine StencilCode StencilRankLayout StencilPort StencilShape StencilFull
open StencilIndexState StencilRelink StencilTickRead
open RollCode (Tape setI)
open RollKernel (Recipe)
open FiveStore (Store Vec width augment reset)
open TensorBlocks (Table)
open StencilRank (Same)

variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F} {s : Store F}
  {N w q e n k j D : Nat} {sh : TensorAVZ.Shape} {t : Table} (a : Recipe sh q e)

set_option maxHeartbeats 1200000

structure Moved (D : Nat) (x y : Tape F) : Prop where
  alloc : x.ix 2≤y.ix 2
  fixed : ∀ i, i≠2 → (i<7 ∨ 22≤i ∧ i<D) → y.ix i=x.ix i
  mem : y.mem=x.mem

omit [DecidableEq F] in
theorem relocate (h : Buffer t s N w D x) (g : Moved D x y) :
    Recyclable t s N w y ∧ D=y.ix (header t+5)+N ∧
    Eligible t N w D y ∧ header t+8+N≤y.ix (header t+4) := by
  have p := h.live
  have lo := (headroom t).1
  have ptr := h.ptr
  have l := p.free
  have r := p.apart
  have top := h.directory.labels.1
  have hi (i : Nat) (k : header t ≤ i) (b : i<D) : y.ix i=x.ix i :=
    g.fixed _ (by omega) (by omega)
  have fix (i : Nat) (bound : i<7) (ne : i≠2) : y.ix i=x.ix i :=
    g.fixed _ ne (.inl bound)
  have keep {i : Nat} {u : F} (v : Stored t x i u) : Stored t y i u := by
    unfold Stored
    rw [hi _ (by omega) (by omega),g.mem]
    exact v
  have factors : RollRowSetup.Entry t N N w N (StencilFactors.arrays s) y := by
    refine ⟨(fix _ (by decide) (by decide)).trans p.factors.dim,
      (fix _ (by decide) (by decide)).trans p.factors.rows,
      (fix _ (by decide) (by decide)).trans p.factors.inner,
      (fix _ (by decide) (by decide)).trans p.factors.cols,
      Nat.le_trans p.factors.reserve g.alloc,?_,?_,?_,?_,?_,?_⟩
    · rw [fix _ (by decide) (by decide)];exact p.factors.leftLo
    · rw [fix _ (by decide) (by decide)];exact p.factors.rightLo
    · rw [fix _ (by decide) (by decide)];exact Nat.le_trans p.factors.leftSpace g.alloc
    · rw [fix _ (by decide) (by decide)];exact Nat.le_trans p.factors.rightSpace g.alloc
    · rw [fix _ (by decide) (by decide),g.mem];exact p.factors.left
    · rw [fix _ (by decide) (by decide),g.mem];exact p.factors.right
  have ep : Eligible t N w D y := by
    unfold Eligible Apart After
    rw [hi _ (by omega) (by omega),hi _ (by omega) (by omega),hi _ (by omega) (by omega),
      fix _ (by decide) (by decide)]
    exact h.directory.eligible
  refine ⟨⟨⟨factors,p.fit,(hi _ (by omega) (by omega)).trans p.dim,
    by rw [hi _ (by omega) (by omega)];exact p.lptr,
    by rw [hi _ (by omega) (by omega)];exact p.rptr,p.left,p.right,?_,?_,?_,?_,?_,
    by rw [hi _ (by omega) (by omega)];exact p.cacheStart,?_⟩,
    (hi _ (by omega) (by omega)).trans p.width,
    by rw [hi _ (by omega) (by omega)];exact p.free,?_,p.positive,p.narrow⟩,
    by rw [hi _ (by omega) (by omega)];exact ptr,ep,
    by rw [hi _ (by omega) (by omega)];exact top⟩
  · intro i h'
    rw [hi (header t+4) (by omega) (by omega),hi (header t+1) (by omega) (by omega),
      hi _ (by omega) (by omega)]
    exact p.rows i h'
  · intro i h'
    rw [hi (header t+5) (by omega) (by omega),hi (header t+6) (by omega) (by omega),
      hi _ (by omega) (by omega)]
    exact p.cols i h'
  · intro i h';rw [hi _ (by omega) (by omega)];exact keep (p.leftCoeff i h')
  · intro i h';rw [hi _ (by omega) (by omega)];exact keep (p.rightCoeff i h')
  · intro i ai j aj;rw [hi _ (by omega) (by omega)];exact keep (p.base i ai j aj)
  · rw [hi _ (by omega) (by omega)];exact Nat.le_trans p.cacheEnd g.alloc
  · rw [hi _ (by omega) (by omega),hi _ (by omega) (by omega)];exact p.apart


theorem fresh (hn : 0<N) (p : Recyclable t s N w x) (m : Materialized t s N x y) :
    ∃ u, StencilCode.Runs (StencilRefresh.cmd t) y u (StencilRefresh.cost N w) ∧
      Ready t (reset s) N w u ∧ Stay t N x u ∧ After t N w u ∧ x.ix 2≤u.ix (header t+1) := by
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
  refine ⟨u,e.seq g,StencilRankLayout.restored p m f r,⟨by rw [r.free];omega,?_,⟨r.lptr,r.rptr⟩,?_,?_⟩,?_,?_⟩
  · intro i l lt
    rw [r.mem,f.stable i (by omega) (by omega),m.stable i l (by omega)]
  · intro i hi
    exact (r.high _ hi).trans (keep i (by omega))
  · rw [r.base,f.base];omega

  · unfold After
    rw [r.lowV,r.cache]
    exact f.v.finish
  · rw [r.base,f.base];exact start

theorem grow (hu : w≤TensorAVZ.middle sh N) (p : Recyclable a.tab s N w x) :
    ∃ y, Runs (StencilTick.flush a) x y (StencilRepeat.fee a N+1) ∧
      Live a.tab (reset s) N w y ∧ Stay a.tab N x y ∧ After a.tab N w y ∧ x.ix 2≤y.ix (header a.tab+1) := by
  have hn := Nat.lt_of_lt_of_le p.positive p.narrow
  obtain ⟨z,g,m⟩ := StencilFull.run a hn hu p.toEntry
  obtain ⟨y,h,r,e,b,grow⟩ := fresh hn p m
  have f : Same y (act y (.set 9 0)) := by
    refine ⟨?_,fun _ _ _ => rfl⟩
    intro i hi
    simp only [act,setI,put,show i≠9 by omega,ite_false]
  refine ⟨_,((g.seq h).mono (StencilRepeat.charged a hn p.narrow)).seq
    (Runs.atom _ (.set 9 0)),⟨StencilRank.same r f rfl,rfl⟩,e.trans (StencilRank.keep r f),?_,by have := (headroom a.tab).1;rw [f.fixed _ (by omega)];exact grow⟩
  have := (headroom a.tab).1
  unfold After
  rw [f.fixed _ (by omega),f.fixed _ (by omega)]
  exact b

theorem run (hu : w≤TensorAVZ.middle sh N) (p : Buffer a.tab s N w D x) (m : Moved D x y) :
    ∃ z, Runs (StencilBufferIO.flush a) y z (StencilBufferIO.fee a N) ∧
      Buffer a.tab (reset s) N w D z ∧ Frame a.tab N D y z ∧
      y.ix 2≤z.ix (header a.tab+1) := by
  obtain ⟨r,d,b,l⟩ := relocate p m
  obtain ⟨v,g,h,vf,f,hi⟩ := grow a hu r
  have ptr : D=v.ix (header a.tab+5)+N := by rw [vf.owners.2];exact d
  have space : StencilInstall.Space a.tab N w D v :=
    ⟨manual b vf f,by rw [vf.owners.1];exact l,ptr⟩
  obtain ⟨z,e,k,wf⟩ := StencilInstall.run h space
  have frame := installed wf
  exact ⟨z,g.seq e,⟨k,wf.indexed,by rw [frame.owners.2];exact ptr,k.positive⟩,
    (old vf d).trans frame,Nat.le_trans hi frame.base⟩

#print axioms run
end PortScanFlush
