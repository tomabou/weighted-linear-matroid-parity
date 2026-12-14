import StencilOwners
import StencilShape

/-! The two public headers are set by ordinary moves. The first is
the compact matrix-call ABI; the second protects the persistent sparse
state against a nested matrix call. -/
namespace StencilPublish
open Lean.Grind ParityMachine StencilCode
open RollCode (Tape setI)

def write (d : Nat) : List Atom :=
  [.mov (d+1) 17,.mov (d+2) 13,.mov (d+3) 14,.mov (d+6) 2,
   .mov 0 15,.mov 1 d,.mov 2 3,.mov 3 16,.mov 4 d,.mov 5 (d+7),.mov 6 d]

def cmd (d : Nat) := StencilOwners.cmd d ;;ₜ block (write d)
def fee (N : Nat) := StencilOwners.fee N+11

variable {F : Type} [Field F] [DecidableEq F] {x y : Tape F}
  {d N w L R : Nat}

structure Changed (x y : Tape F) (d : Nat) : Prop where
  lowU : y.ix 0=x.ix 15
  dim : y.ix 1=x.ix d
  free : y.ix 2=x.ix 3
  lowV : y.ix 3=x.ix 16
  rows : y.ix 4=x.ix d
  inner : y.ix 5=x.ix (d+7)
  cols : y.ix 6=x.ix d
  base : y.ix (d+1)=x.ix 17
  left : y.ix (d+2)=x.ix 13
  right : y.ix (d+3)=x.ix 14
  cache : y.ix (d+6)=x.ix 2
  fixed : ∀ i, 8≤i → i≠d+1 → i≠d+2 → i≠d+3 → i≠d+6 → y.ix i=x.ix i
  mem : y.mem=x.mem

theorem change (x : Tape F) (lo : 22≤d) :
    ∃ y, Runs (block (write d)) x y 11 ∧ Changed x y d := by
  refine ⟨_,straight x _,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  all_goals
    simp only [write,after,act,setI,put,ite_true]
    intros
    grind

structure Result (x y : Tape F) (d N w L R : Nat) : Prop where
  lowU : y.ix 0=x.ix 15
  dim : y.ix 1=N
  free : y.ix 2=x.ix 2+N
  lowV : y.ix 3=x.ix 16
  rows : y.ix 4=N
  inner : y.ix 5=w
  cols : y.ix 6=N
  count : y.ix d=N
  base : y.ix (d+1)=x.ix 17
  left : y.ix (d+2)=x.ix 13
  right : y.ix (d+3)=x.ix 14
  lptr : y.ix (d+4)=L
  rptr : y.ix (d+5)=R
  cache : y.ix (d+6)=x.ix 2
  width : y.ix (d+7)=w
  rowId : ∀ i, i<N → y.ix (L+i)=x.ix 17+i*N
  colId : ∀ i, i<N → y.ix (R+i)=x.ix 2+i
  high : ∀ i, R+N≤i → y.ix i=x.ix i
  mem : y.mem=x.mem

theorem run (e : StencilOwners.Header x d N L R) (width : x.ix (d+7)=w) :
    ∃ y, Runs (cmd d) x y (fee N) ∧ Result x y d N w L R := by
  obtain ⟨z,f,p⟩ := StencilOwners.run e
  obtain ⟨y,g,r⟩ := change z e.big
  have := e.big
  have := e.left
  have := e.apart
  have keep (i : Nat) (l : i=2 ∨ 8≤i) (u : i≤d+7) : z.ix i=x.ix i :=
    p.fixed i (by unfold StencilOwners.Free;omega)
  have fresh (i : Nat) (l : d+7≤i) : y.ix i=z.ix i :=
    r.fixed i (by omega) (by omega) (by omega) (by omega) (by omega)
  have dim := (keep d (by omega) (by omega)).trans e.dim
  have cap := (keep (d+7) (by omega) (by omega)).trans width
  refine ⟨y,f.seq g,r.lowU.trans (keep _ (by omega) (by omega)),r.dim.trans dim,
    r.free.trans p.cache,r.lowV.trans (keep _ (by omega) (by omega)),r.rows.trans dim,
    r.inner.trans cap,r.cols.trans dim,?_,r.base.trans (keep _ (by omega) (by omega)),
    r.left.trans (keep _ (by omega) (by omega)),r.right.trans (keep _ (by omega) (by omega)),
    ?_,?_,r.cache.trans (keep _ (by omega) (by omega)),(fresh _ (by omega)).trans cap,
    fun i hi => (fresh _ (by omega)).trans (p.rows i hi),
    fun i hi => (fresh _ (by omega)).trans (p.cols i hi),?_,r.mem.trans p.mem⟩
  · exact (r.fixed _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans dim
  · rw [r.fixed _ (by omega) (by omega) (by omega) (by omega) (by omega),
      keep _ (by omega) (by omega),e.lp]
  · rw [r.fixed _ (by omega) (by omega) (by omega) (by omega) (by omega),
      keep _ (by omega) (by omega),e.rp]
  · intro i hi
    exact (fresh _ (by omega)).trans (p.fixed _ (by unfold StencilOwners.Free;omega))

#print axioms change
#print axioms run
end StencilPublish
