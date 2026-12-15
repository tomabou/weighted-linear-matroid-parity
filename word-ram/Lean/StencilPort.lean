import StencilReset
import StencilFactors

/-!
Call boundary between the chronological, fixed-width low-rank array
product and the sparse reset pass. Old read-only data precede the
reserved cache, which itself precedes the allocation frontier. Selector
banks and the seven-word header survive both routines. The product
row stride is returned by actual code and is not an argument.
-/
namespace StencilPort
open Lean.Grind StencilCode StencilModel StencilFactors ParityMachine
open RollCode (Tape setI)
open RollKernel (Recipe height)
open FiveStore (Store)
open TensorBlocks (Table)

def header (t : Table) := 22+RollRowRoute.fence t
def setup (d : Nat) : List Atom :=
  [.mov 9 2,.mov 2 0,.mov 0 d,.mov 1 (d+1),.mov 4 (d+2),.mov 5 (d+3),
   .mov 6 (d+4),.mov 7 (d+5),.mov 8 (d+6)]

variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F} {s : Store F}
  {t : Table} {N w d q e : Nat} {sh : TensorAVZ.Shape} {a : Recipe sh q e}

def Stored (t : Table) (x : Tape F) (i : Nat) (v : F) :=
  RollRoute.reserve t≤i ∧ i<x.ix (header t+6) ∧ x.mem i=v

structure Entry (t : Table) (s : Store F) (N w : Nat) (x : Tape F) : Prop where
  factors : RollRowSetup.Entry t N N w N (arrays s) x
  fit : FiveStore.width s≤w
  dim : x.ix (header t)=N
  lptr : header t+7 ≤ x.ix (header t+4)
  rptr : header t+7 ≤ x.ix (header t+5)
  left : ∀ i, i<N → src s.left i<N
  right : ∀ j, j<N → src s.right j<N
  rows : ∀ i, i<N → x.ix (x.ix (header t+4)+i)=x.ix (header t+1)+src s.left i*N
  cols : ∀ j, j<N → x.ix (x.ix (header t+5)+j)=x.ix (header t+6)+src s.right j
  leftCoeff : ∀ i, i<N → Stored t x (x.ix (header t+2)+i) (wt s.left i)
  rightCoeff : ∀ j, j<N → Stored t x (x.ix (header t+3)+j) (wt s.right j)
  base : ∀ i, i<N → ∀ j, j<N → Stored t x (x.ix (header t+1)+i*N+j) (s.base i j)
  cacheStart : RollRoute.reserve t≤x.ix (header t+6)
  cacheEnd : x.ix (header t+6)+N≤x.ix 2

structure Routed (d : Nat) (y z : Tape F) : Prop where
  out : z.ix 9=y.ix 2
  product : z.ix 2=y.ix 0
  stride : z.ix 3=y.ix 3
  dim : z.ix 0=y.ix d
  base : z.ix 1=y.ix (d+1)
  left : z.ix 4=y.ix (d+2)
  right : z.ix 5=y.ix (d+3)
  lptr : z.ix 6=y.ix (d+4)
  rptr : z.ix 7=y.ix (d+5)
  cache : z.ix 8=y.ix (d+6)
  high : ∀ i, 10≤i → z.ix i=y.ix i
  mem : z.mem=y.mem

theorem route (y : Tape F) (lo : 22≤d) :
    ∃ z, Runs (block (setup d)) y z 9 ∧ Routed d y z := by
  refine ⟨_,straight y (setup d),rfl,rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  all_goals
    simp only [setup,after,act,setI,put,ite_true]
    intros
    grind

theorem headroom (t : Table) : 22≤header t ∧ RollRowRoute.fence t+1≤header t := by
  unfold header;omega

omit [DecidableEq F] in
theorem linked (hn : 0<N) (p : Entry a.tab s N w x)
    (r : RollRowFull.Output a N N w N (arrays s) x y) (f : Routed (header a.tab) y z) :
    Input s N (y.ix 3) z := by
  let H := header a.tab
  have l : 22≤H := (headroom a.tab).1
  have e : RollRowRoute.fence a.tab+1≤H := (headroom a.tab).2
  have keep (i : Nat) (le : H≤i) : y.ix i=x.ix i := r.high i (by omega)
  have saved (i : Nat) (le : H≤i) : z.ix i=x.ix i :=
    (f.high i (by omega)).trans (keep _ le)
  have org : z.ix 1=x.ix (H+1) := f.base.trans (keep _ (Nat.le_add_right H 1))
  have L : z.ix 6=x.ix (H+4) := f.lptr.trans (keep _ (Nat.le_add_right H 4))
  have R : z.ix 7=x.ix (H+5) := f.rptr.trans (keep _ (Nat.le_add_right H 5))
  have cache : z.ix 8=x.ix (H+6) := f.cache.trans (keep _ (Nat.le_add_right H 6))
  have dim : z.ix 0=N := f.dim.trans ((keep _ (Nat.le_refl H)).trans p.dim)
  have low := RollRowRoute.floor a.tab
  have cs : RollRoute.reserve a.tab≤x.ix (H+6) := p.cacheStart
  have ce : x.ix (H+6)+N≤x.ix 2 := p.cacheEnd
  have start := r.start
  have endPtr := r.space
  have shape := r.dim
  have limit : y.ix 1=y.ix 0+y.ix 3*y.ix 3 := by
    rw [r.stride,shape,RollBlocks.square,Nat.mul_pow]
  have wide : N≤y.ix 3 := by rw [r.stride];exact (RollKernel.dimensions a hn).1
  have old {i : Nat} {v : F} (h : Stored a.tab x i v) : Known z i v := by
    obtain ⟨m,k,b⟩ := h
    change i<x.ix (H+6) at k
    exact ⟨by omega,Or.inl (by rw [cache];exact k),by rw [f.mem,r.stable i m (by omega),b]⟩
  have lp : H+7≤x.ix (H+4) := p.lptr
  have rp : H+7≤x.ix (H+5) := p.rptr
  refine ⟨⟨by rw [L];omega,by rw [R];omega,p.left,p.right,?_,?_,?_,?_,?_⟩,
    dim,f.stride,wide,by omega,by rw [f.out];omega,?_⟩
  · intro i hi
    rw [L,org,saved _ (by omega)]
    exact p.rows i hi
  · intro j hj
    rw [R,cache,saved _ (by omega)]
    exact p.cols j hj
  · intro i hi
    rw [f.left,keep _ (Nat.le_add_right H 2)]
    exact old (p.leftCoeff i hi)
  · intro j hj
    rw [f.right,keep _ (Nat.le_add_right H 3)]
    exact old (p.rightCoeff j hj)
  · intro i hi j hj
    rw [org];exact old (p.base i hi j hj)
  · intro i hi j hj
    have good := RollLayer.address (Nat.lt_of_lt_of_le hi wide) (Nat.lt_of_lt_of_le hj wide)
    rw [f.product]
    exact ⟨by omega,Or.inr ⟨by omega,by rw [f.out];omega⟩,
      by rw [f.mem,r.read _ hi _ hj,StencilFactors.value _ p.fit]⟩

#print axioms route
#print axioms linked
end StencilPort
