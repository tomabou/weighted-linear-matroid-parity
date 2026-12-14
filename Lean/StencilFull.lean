import StencilPort

/-!
Fixed instruction list for dense materialization of a buffered store.
This includes the width-b rank product (packing, recursion and
unpacking), sparse base action and mixed terms, and all destination
writes. Every instruction is field independent. Output registers 9 and
21 delimit the new compact base, register 0 holds the dimension. The
sparse slot banks and rank factors still describe the old state until
a distinct descriptor-reinitialization operation is performed.
-/
namespace StencilFull
open Lean.Grind StencilCode StencilModel StencilFactors StencilPort
open RollCode (Tape pack)
open RollKernel (Recipe height)
open FiveStore (Store)
open ParityCode (Ctrl Program Scalars code)

variable {F P : Type} [Field F] [DecidableEq F] {x y z : Tape F} {s : Store F}
  {N w n k D q e : Nat} {sh : TensorAVZ.Shape} (a : Recipe sh q e)

def cmd := (.part (RollRowFull.cmd a) ;;ₜ block (setup (header a.tab))) ;;ₜ StencilReset.cmd
def program (origin : Nat) := emit (cmd a) origin
def factor := RollRowFull.factor a + 9 + StencilReset.factor a.tab.d
def fee (N : Nat) := TensorLoopPrice.period a.tab (factor a) N
def coeff (D : Nat) := factor a*(D*a.tab.d)^3

theorem rate (hd : 0<D) (hn : 0<n) : fee a (D*n)^q ≤ coeff a D^q*n^e :=
  TensorLoopPrice.scale a.positive a.upper hn hd a.rank (Nat.le_refl _)

theorem room (hn : 0<N) :
    N^2 ≤ (height a N+1)*(max a.tab.r (a.tab.d*a.tab.d))^height a N := by
  have side := (RollKernel.dimensions a hn).1
  have sq := Nat.pow_le_pow_left side 2
  rw [Nat.pow_two (a.tab.d^_),←Nat.mul_pow] at sq
  exact Nat.le_trans (Nat.le_trans sq (Nat.pow_le_pow_left (Nat.le_max_right _ _) _))
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem charged (hn : 0<N) :
    (RollRowFull.fee a N+9)+StencilReset.factor a.tab.d*N^2 ≤ fee a N := by
  have sq := room a hn
  have pos : 1≤N^2 := Nat.pow_pos hn
  have le := Nat.mul_le_mul_left (StencilReset.factor a.tab.d) sq
  unfold RollRowFull.fee fee TensorLoopPrice.period factor
  rw [Nat.add_mul _ (StencilReset.factor a.tab.d),Nat.add_mul _ 9,
    Nat.add_mul _ (StencilReset.factor a.tab.d*_ ),Nat.add_mul _ (9*_),
    Nat.mul_assoc 9,Nat.mul_assoc (StencilReset.factor a.tab.d)]
  unfold height at *
  omega

structure Materialized (t : TensorBlocks.Table) (s : Store F) (N : Nat) (x y : Tape F) : Prop where
  dim : y.ix 0=N
  start : x.ix 2≤y.ix 9
  limit : y.ix 21=y.ix 9+N*N
  high : ∀ i, header t≤i → y.ix i=x.ix i
  stable : ∀ i, RollRoute.reserve t≤i → i<x.ix (header t+6) → y.mem i=x.mem i
  base : ∀ i, i<N → ∀ j, j<N → y.mem (y.ix 9+i*N+j)=(FiveStore.reset s).base i j

theorem run (hn : 0<N) (hu : w≤TensorAVZ.middle sh N)
    (p : Entry a.tab s N w x) :
    ∃ y, Runs (cmd a) x y (fee a N) ∧ Materialized a.tab s N x y := by
  obtain ⟨v,e,r⟩ := RollRowFull.run a hn (Nat.le_refl _) hu (Nat.le_refl _) p.factors
  obtain ⟨lo,hi⟩ := headroom a.tab
  obtain ⟨z,f,u⟩ := route v lo
  have input := StencilPort.linked hn p r u
  obtain ⟨y,g,l⟩ := StencilReset.execute input
  have large : v.ix 3≤a.tab.d*N := by
    rw [r.stride];exact (FiveBoundTensor.padding a.tab.wide hn).2
  have done := ((part e).seq f).seq (g.mono (StencilReset.charged hn large))
  have dest := l.index 9 (Or.inl (by decide))
  have keep (i : Nat) (le : header a.tab≤i) : z.ix i=x.ix i :=
    (u.high i (by omega)).trans (r.high i (by omega))
  have ctr : z.ix 8=x.ix (header a.tab+6) := u.cache.trans (r.high _ (by omega))
  refine ⟨y,done.mono (charged a hn),(l.index _ (Or.inl (by decide))).trans input.dim,?_,
    by rw [dest];exact l.dest,?_,?_,?_⟩
  · rw [dest,u.out]
    have := r.start
    have := r.space
    have := r.dim
    omega
  · intro i h
    exact (l.index i (Or.inr (by omega))).trans (keep i h)
  · intro i hlow lt
    have := RollRowRoute.floor a.tab
    have := p.cacheEnd
    rw [l.stable i (by omega) (Or.inl (by omega)),u.mem,r.stable i hlow (by omega)]
  · intro i li j lj
    rw [dest];exact l.done i li j lj

variable [IntModule P] [LE P] [DecidableLE P]

theorem segment (hn : 0<N) (hu : w≤TensorAVZ.middle sh N)
    (sc : Scalars P) (u : ParityCode.Input F P) (ctrl : Ctrl F P) (front back : Program)
    (p : Entry a.tab s N w x) :
    ∃ y j, ParityRectRun.Segment
      (code (front ++ program a front.length ++ back) sc u)
      (pack ctrl x front.length) (pack ctrl y (front.length+size (cmd a))) j ∧
      j≤fee a N ∧ Materialized a.tab s N x y := by
  obtain ⟨y,e,r⟩ := run a hn hu p
  obtain ⟨j,g,l⟩ := bounded sc u e ctrl front back
  exact ⟨y,j,g,l,r⟩

theorem rect64 (b : Recipe .rect (2*k) (4*k+1)) (hn : 0<n)
    (sc : Scalars P) (u : ParityCode.Input F P) (ctrl : Ctrl F P) (front back : Program)
    (p : Entry b.tab s (64*n) (FiveBound.width n) x) :
    ∃ y j, ParityRectRun.Segment
      (code (front ++ program b front.length ++ back) sc u)
      (pack ctrl x front.length) (pack ctrl y (front.length+size (cmd b))) j ∧
      j≤fee b (64*n) ∧ j^(2*k)≤(coeff b 64)^(2*k)*n^(4*k+1) ∧
      Materialized b.tab s (64*n) x y := by
  have padded : FiveBound.width n ≤ TensorAVZ.middle .rect (64*n) :=
    FiveBound.width_iff.mpr (Nat.le_trans (by omega) (FiveBound.width_cover (64*n)))
  obtain ⟨y,j,g,l,r⟩ := segment b (by omega) padded sc u ctrl front back p
  exact ⟨y,j,g,l,Nat.le_trans (Nat.pow_le_pow_left l _) (rate b (by decide : 0<64) hn),r⟩

#print axioms rate
#print axioms charged
#print axioms run
#print axioms segment
#print axioms rect64
end StencilFull
