import StencilTick

/-!
The rank command either preserves the entire index directory and all
base/factor addresses, or publishes an allocation where the cache follows
the last factor.  In particular it never requires a directory rebuild
when the transcript does not contain a billed reset.
-/
namespace StencilTickRead
open Lean.Grind ParityMachine StencilCode StencilRankLayout StencilPort StencilShape StencilFull
open RollCode (Tape setI)
open RollKernel (Recipe)
open FiveStore (Store Vec width augment reset)
open FiveStoreBudget (tick rotate)
open TensorBlocks (Table)
open StencilRank (Same)

variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F} {s : Store F}
  {u v : Vec F} {N w q e n k j : Nat} {sh : TensorAVZ.Shape} {t : Table}
  (a : Recipe sh q e)

def After (t : Table) (N w : Nat) (y : Tape F) :=
  y.ix 3+w*N≤y.ix (header t+6)
def Apart (t : Table) (N w : Nat) (y : Tape F) :=
  y.ix (header t+6)+N≤y.ix 3 ∨ After t N w y

structure Effect (t : Table) (N w j : Nat) (x y : Tape F) : Prop extends Stay t N x y where
  bit : j≤1
  unchanged : j=0 → Same x y
  moved : 0<j → After t N w y

omit [Field F] [DecidableEq F] in
theorem directory (r : Effect t N w j x y) (p : Apart t N w x) : Apart t N w y := by
  by_cases h : j=0
  · have f := r.unchanged h
    have := (headroom t).1
    unfold Apart After
    rw [f.fixed _ (by omega),f.fixed _ (by omega)]
    exact p
  exact Or.inr (r.moved (by omega))

omit [Field F] [DecidableEq F] in
theorem trans (p : Same x y) (q : Same y z) : Same x z :=
  ⟨fun i h => (q.fixed i h).trans (p.fixed i h),
    fun i l h => (q.old i l (by rw [p.fixed _ (by decide)];exact h)).trans (p.old i l h)⟩

theorem refresh (hn : 0<N) (p : Recyclable t s N w x) (m : Materialized t s N x y) :
    ∃ u, StencilCode.Runs (StencilRefresh.cmd t) y u (StencilRefresh.cost N w) ∧
      Ready t (reset s) N w u ∧ Stay t N x u ∧ After t N w u := by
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
  refine ⟨u,e.seq g,StencilRankLayout.restored p m f r,⟨by rw [r.free];omega,?_,⟨r.lptr,r.rptr⟩,?_,?_⟩,?_⟩
  · intro i l lt
    rw [r.mem,f.stable i (by omega) (by omega),m.stable i l (by omega)]
  · intro i hi
    exact (r.high _ hi).trans (keep i (by omega))
  · rw [r.base,f.base];omega

  · unfold After
    rw [r.lowV,r.cache]
    exact f.v.finish

theorem explicit (hu : w≤TensorAVZ.middle sh N) (p : Live a.tab s N w x) :
    ∃ y, Runs (StencilTick.flush a) x y (StencilRepeat.fee a N+1) ∧
      Live a.tab (reset s) N w y ∧ Stay a.tab N x y ∧ After a.tab N w y := by
  have hn := Nat.lt_of_lt_of_le p.positive p.narrow
  obtain ⟨z,g,m⟩ := StencilFull.run a hn hu p.toEntry
  obtain ⟨y,h,r,e,b⟩ := refresh hn p.toRecyclable m
  have f : Same y (act y (.set 9 0)) := by
    refine ⟨?_,fun _ _ _ => rfl⟩
    intro i hi
    simp only [act,setI,put,show i≠9 by omega,ite_false]
  refine ⟨_,((g.seq h).mono (StencilRepeat.charged a hn p.narrow)).seq
    (Runs.atom _ (.set 9 0)),⟨StencilRank.same r f rfl,rfl⟩,e.trans (StencilRank.keep r f),?_⟩
  have := (headroom a.tab).1
  unfold After
  rw [f.fixed _ (by omega),f.fixed _ (by omega)]
  exact b

theorem prefixRun (p : Live t s N w x) (lt : width s<w)
    (args : StencilRankWrite.Arguments x u v N w) :
    ∃ y, Runs (.part StencilRankAppend.cmd ;;ₜ .part StencilTick.prepare) x y (42*(N*w)+2) ∧
      Live t (augment s u v) N w y ∧ Same x y ∧ y.ix 15=w-1 := by
  have safe : StencilRankWrite.Safe x u v N w (width s) :=
    ⟨args,p.factors.dim,p.factors.inner,p.count,lt,p.factors.leftLo,p.order.factors⟩
  obtain ⟨b,e,r⟩ := StencilRankAppend.run safe p.factors.rows
  have a := (StencilRank.updated p lt r).1
  have f : Same x b := ⟨fun _ _ => r.fixed _ (by omega),fun _ l h => r.old _ ⟨l,Or.inl h⟩⟩
  let z := RollCode.act (RollCode.act b (.mov 15 5)) (.dec 15)
  have g : Same b z := by
    refine ⟨?_,fun _ _ _ => rfl⟩
    intro i hi
    simp only [z,RollCode.act,setI,put,show i≠15 by omega,ite_false]
  have l := StencilRankAppend.charged (Nat.lt_of_lt_of_le p.positive p.narrow) lt
  exact ⟨z,(part (e.mono l)).seq (part ((RollCode.Runs.atom _ _).seq (RollCode.Runs.atom _ _))),
    ⟨StencilRank.same a.toReady g rfl,a.count⟩,trans f g,
    by simp [z,RollCode.act,setI,put,a.factors.inner]⟩

theorem run (hu : w≤TensorAVZ.middle sh N) (p : Live a.tab s N w x)
    (lt : width s<w) (args : StencilRankWrite.Arguments x u v N w) :
    ∃ y s' j, tick w s (.rank u v)=some (s',j) ∧
      Runs (StencilTick.cmd a) x y (StencilTick.fee a N w j) ∧
      Live a.tab s' N w y ∧ width s'<w ∧ Effect a.tab N w j x y := by
  obtain ⟨z,⟨i,g,c⟩,r,f,limit⟩ := prefixRun p lt args
  have pos := p.positive
  have npos := Nat.lt_of_lt_of_le pos p.narrow
  have area := Nat.mul_pos npos pos
  have dim := r.count
  have stay := StencilRank.keep p.toReady f
  have small := FiveStoreBudget.rotate_width (augment s u v) pos
  suffices ∃ y, Runs (StencilTick.cmd a) x y (StencilTick.fee a N w (rotate w (augment s u v)).2) ∧
      Live a.tab (rotate w (augment s u v)).1 N w y ∧
      Effect a.tab N w (rotate w (augment s u v)).2 x y by
    obtain ⟨y,e,h,k⟩ := this
    exact ⟨y,(rotate w (augment s u v)).1,(rotate w (augment s u v)).2,rfl,e,h,small,k⟩
  unfold rotate
  split
  next full =>
    obtain ⟨y,⟨j,b,k⟩,s',w',a'⟩ := explicit a hu r
    have go : z.ix 15<z.ix 9 := by omega
    have stop : y.ix 9≤y.ix 15 := by rw [s'.count];exact Nat.zero_le _
    refine ⟨y,⟨_,g.seq (.again go b (.stop stop)),?_⟩,s',⟨stay.trans w',by simp,
      by simp,fun _ => a'⟩⟩
    simp only [StencilTick.fee,Nat.one_mul];omega
  next partialCase =>
    have stop : z.ix 9≤z.ix 15 := by omega
    refine ⟨z,⟨_,g.seq (.stop stop),?_⟩,r,⟨stay,by simp,fun _ => f,by simp⟩⟩
    simp only [StencilTick.fee,Nat.zero_mul];omega

#print axioms directory
#print axioms explicit
#print axioms run
end StencilTickRead
