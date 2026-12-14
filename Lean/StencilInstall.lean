import StencilCatalog
import StencilLink
import StencilRawRead
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Complete, fixed directory installation for either canonical startup
or rebuilt storage. Every link, descriptor, quotient, remainder and
handle is written by primitive index instructions. The matrix tape,
the factor headers, and selector ownership banks are untouched.
-/
namespace StencilInstall
open Lean.Grind StencilCode StencilDirectory StencilPort StencilRankLayout
  StencilIndexLive StencilIndexState
open RollCode (Tape pack)
open TensorBlocks (Table)
open FiveStore (Store)
variable {F P : Type} [Field F] [DecidableEq F] {x y : Tape F}
  {N w D : Nat} {t : Table} {s : Store F}

def cmd (t : Table) :=
  (StencilLink.cmd (header t+1) 5 1 1 ;;ₜ StencilLink.cmd 3 1 5 1) ;;ₜ StencilCatalog.cmd t

structure Space (t : Table) (N w D : Nat) (x : Tape F) : Prop where
  eligible : Eligible t N w D x
  offset : header t+8+N≤x.ix (header t+4)
  ptr : D=x.ix (header t+5)+N

structure Output (t : Table) (N w D : Nat) (x y : Tape F) : Prop where
  mem : y.mem=x.mem
  kept : Kept t N x y
  indexed : Indexed t N w D y
  free : ∀ k, D+N*9≤k → k<x.ix (header t+1) → y.ix k=x.ix k
  upper : ∀ k, x.ix 2≤k → y.ix k=x.ix k

theorem charged (p : Layout) (pos : 0<p.w) (narrow : p.w≤p.N) :
    (StencilLink.cost p.w p.N p.N+StencilLink.cost p.N p.w p.N)+StencilCatalog.cost p
      ≤ 256*p.N^2 := by
  have hn : 0<p.N := by omega
  have one := Nat.le_mul_of_pos_right p.N hn
  have narrowMul := Nat.mul_le_mul_left p.N narrow
  unfold StencilLink.cost StencilCatalog.cost StencilCursor.cost StencilBump.fee
  simp only [Nat.pow_two,Nat.mul_add,Nat.mul_left_comm p.N 6,Nat.mul_left_comm p.w 6,
    Nat.mul_left_comm p.N 4,Nat.mul_comm p.w p.N]
  omega

set_option maxHeartbeats 1400000 in
theorem run (p : Live t s N w x) (space : Space t N w D x) :
    ∃ y, Runs (cmd t) x y (256*N^2) ∧ Live t s N w y ∧ Output t N w D x y := by
  let H := header t
  let A := x.ix (H+1)
  let V := x.ix 3
  let C := x.ix (H+6)
  let plan := layout t N w D x
  have lo : 22≤H := (headroom t).1
  have hn := Nat.lt_of_lt_of_le p.positive p.narrow
  have pos := p.positive
  have l : H+8+N≤x.ix (H+4) := space.offset
  have r : x.ix (H+4)+N≤x.ix (H+5) := p.apart
  have d : D=x.ix (H+5)+N := space.ptr
  have a : D+N*9≤A := space.eligible.2.1
  have lc : A+N*N≤x.ix (H+2) := p.order.base
  have rc : x.ix (H+2)+N≤x.ix (H+3) := p.order.left
  have u : x.ix (H+3)+N≤x.ix 0 := p.order.right
  have v : x.ix 0+N*w≤V := p.order.factors
  have cv : C+N≤V ∨ V+w*N≤C := space.eligible.2.2
  have c : x.ix (H+3)+(N-1)<C := (p.rightCoeff (N-1) (by omega)).2.1
  have cap : C+N≤x.ix 2 := p.cacheEnd
  have lim : V+w*N≤x.ix 2 := p.factors.rightSpace
  have dim := p.factors.dim
  have width := p.factors.inner
  obtain ⟨b,g,m⟩ := StencilLink.run (x:=x) (p:=A) (d:=H+1) (b:=5) (r:=1) (c:=1)
    (by omega) (Or.inr (by omega)) rfl (by decide) width (by decide) dim (by decide) dim
  have bdim : b.ix 1=N := (m.fixed _ (by unfold StencilLink.stable StencilLink.lowSafe;omega)).trans dim
  have bwidth : b.ix 5=w := (m.fixed _ (by unfold StencilLink.stable StencilLink.lowSafe;omega)).trans width
  have bv : b.ix 3=V := m.fixed _ (by unfold StencilLink.stable StencilLink.lowSafe;omega)
  obtain ⟨z,f,n⟩ := StencilLink.run (x:=b) (p:=V) (d:=3) (b:=1) (r:=5) (c:=1)
    (by omega) (Or.inl (by decide)) bv (by decide) bdim (by decide) bwidth (by decide) bdim
  have midFixed (k : Nat) (ok : StencilLink.lowSafe k) (safe : (k<A ∨ A+N*N≤k) ∧
      (k<V ∨ V+w*N≤k)) : z.ix k=x.ix k :=
    (n.fixed k ⟨ok,safe.2⟩).trans (m.fixed k ⟨ok,safe.1⟩)
  have mid : Kept t N x z := by
    refine ⟨?_,fun _ _ => congrFun (n.mem.trans m.mem) _⟩
    intro k hk
    unfold keptAt at hk
    apply midFixed k <;> unfold H A V at * <;> first | unfold StencilLink.lowSafe;omega | omega
  have shape : StencilCatalog.Shape plan (H+8) :=
    ⟨pos,by omega,show H+8+N≤D by omega,show D+N*9≤C by omega⟩
  have eq : layout t N w D z=plan := mid.layoutEq
  have zz : D=z.ix (header t+5)+N :=
    by rw [mid.fixed _ (by unfold keptAt;omega)];exact d
  obtain ⟨y,h,k⟩ := StencilCatalog.run t z
    ((mid.fixed 1 (by unfold keptAt;omega)).trans dim)
    ((mid.fixed 5 (by unfold keptAt;omega)).trans width) zz (by rw [eq];exact shape)
  rw [eq] at h k
  have last (i : Nat) (ok : StencilCursor.clean i)
      (safe : (i<H+8 ∨ H+8+N≤i) ∧ (i<D ∨ D+N*9≤i) ∧ (i<C ∨ C+N≤i)) :
      y.ix i=z.ix i := k.stable i ⟨ok,safe⟩
  have allMem := k.mem.trans (n.mem.trans m.mem)
  have kept : Kept t N x y := by
    refine ⟨?_,fun _ _ => congrFun allMem _⟩
    intro i hi
    apply Eq.trans _ (mid.fixed i hi)
    unfold keptAt at hi
    change i<7 ∨ i=9 ∨ H≤i ∧ i<H+8 ∨ x.ix (H+4)≤i ∧ i<x.ix (H+4)+N ∨
      x.ix (H+5)≤i ∧ i<x.ix (H+5)+N at hi
    exact last i (by unfold StencilCursor.clean;omega) (by omega)
  have built : Built plan y := by
    refine ⟨show 22≤D by omega,show 22≤x.ix (H+4) by omega,show 22≤x.ix (H+5) by omega,
      show 22≤C by omega,show 22≤x.ix 0 by omega,show 22≤V by omega,show 22≤A by omega,
      show 22≤x.ix (H+2) by omega,show 22≤x.ix (H+3) by omega,k.node,?_,?_⟩
    · intro j hj
      change j<N*N at hj
      change y.ix (A+j)=A+j+w
      rw [last _ (by unfold StencilCursor.clean;omega) (by omega),
        n.fixed _ (by unfold StencilLink.stable StencilLink.lowSafe;omega),m.words j hj]
    intro j hj
    change j<w*N at hj
    change y.ix (V+j)=V+j+N
    rw [last _ (by unfold StencilCursor.clean;omega) (by omega),n.words j hj]
  have labels : Labeled t N D y :=
    ⟨by rw [kept.fixed _ (by unfold keptAt;omega)];exact l,k.label⟩
  refine ⟨y,((g.seq f).seq h).mono (charged plan p.positive p.narrow),kept.live p,
    allMem,kept,⟨kept.eligible space.eligible,labels,by rw [kept.layoutEq];exact built⟩,?_,?_⟩
  · intro i lower upper
    change i<A at upper
    exact (last i (by unfold StencilCursor.clean;omega) (by omega)).trans
      (midFixed i (by unfold StencilLink.lowSafe;omega) (by omega))
  intro i hi
  exact (last i (by unfold StencilCursor.clean;omega) (by omega)).trans
    (midFixed i (by unfold StencilLink.lowSafe;omega) (by omega))

#print axioms charged
#print axioms run
end StencilInstall
