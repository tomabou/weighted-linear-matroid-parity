import StencilBuild

/-! Re-read a cached row and apply the column selector. The cumulative
rank product is added once; mixed terms in L·A·R are not omitted. -/
namespace StencilEmit
open Lean.Grind ParityMachine StencilModel StencilCode
open RollCode (Tape setI setF)
open FiveStore (Store dot eval)

def setup : List Atom := [.set 11 0,.mov 16 8,.mov 17 7,.mov 19 5]
def cell : List Atom := [.get 18 17,.mul 19 18,.add 16,.store 21 20,
  .inc 11,.inc 16,.inc 17,.inc 19,.inc 20,.inc 21]
def publish := block setup ;;ₜ .loop 11 0 (block cell)

variable {F : Type} [Field F] [DecidableEq F] {s : Store F} {x y : Tape F} {N D i j : Nat}

structure Filled (s : Store F) (N D : Nat) (x y : Tape F) (i j : Nat) : Prop extends Static x y where
  atRow : y.ix 10=i
  atCol : y.ix 11=j
  base : y.ix 12=x.ix 1+i*N+N
  left : y.ix 13=x.ix 4+i
  rowPtr : y.ix 14=x.ix 6+i
  cursor : y.ix 16=x.ix 8+j
  colPtr : y.ix 17=x.ix 7+j
  coeff : y.ix 19=x.ix 5+j
  product : y.ix 20=x.ix 2+i*D+j
  dest : y.ix 21=x.ix 9+i*N+j
  done : Done s N x y i
  row : ∀ k, k<N → y.mem (x.ix 8+k)=cache s i k
  current : ∀ k, k<j → y.mem (x.ix 9+i*N+k)=eval s i k

theorem prepare (r : StencilBuild.Fill s N D x y i N) :
    ∃ z, Runs (block setup) y z 4 ∧ Filled s N D x z i 0 := by
  refine ⟨_,straight y setup,⟨?_,r.stable⟩,r.atRow,rfl,r.base,r.coeff,r.selector,
    r.index 8 (Or.inl (by decide)),r.index 7 (Or.inl (by decide)),r.index 5 (Or.inl (by decide)),
    r.product,r.dest,r.done,r.row,fun _ hk => by omega⟩
  intro k safe
  unfold Free at safe
  simp only [setup,after,act,setI,put,show k≠11 by omega,show k≠16 by omega,
    show k≠17 by omega,show k≠19 by omega,ite_false]
  exact r.index k safe

omit [DecidableEq F] in
theorem write (a : Input s N D x) (hi : i<N) (hj : j<N) (r : Filled s N D x y i j) :
    (after y cell).mem (x.ix 9+i*N+j)=eval s i j ∧
      ∀ k, 0<k → k≠x.ix 9+i*N+j → (after y cell).mem k=y.mem k := by
  have col : y.ix (y.ix 17)=x.ix 8+src s.right j := by
    rw [r.colPtr,r.index _ (Or.inr (by have := a.rptr;omega)),a.cols _ hj]
  have mid := r.row j hj
  have picked := r.row _ (a.right _ hj)
  have coeff : y.mem (y.ix 19)=wt s.right j := by
    rw [r.coeff];exact r.toStatic.read (a.rightCoeff j hj)
  have prod : y.mem (y.ix 20)=dot i j s.uv := by
    rw [r.product];exact r.toStatic.read (a.product i hi j hj)
  have low := a.low
  have nz : y.ix 20 ≠ 0 := by rw [r.product];exact Nat.ne_of_gt (a.product i hi j hj).1
  constructor
  · simp [cell,after,act,setI,setF,put,r.dest,r.cursor,col,show x.ix 8≠0 by omega,
      nz,prod,mid,picked,coeff,eval,StencilModel.right]
  · intro k pos ne
    simp [cell,after,act,setI,setF,put,r.dest,ne,show k≠0 by omega]

theorem step (a : Input s N D x) (hi : i<N) (hj : j<N) (r : Filled s N D x y i j) :
    ∃ z, Runs (block cell) y z 10 ∧ Filled s N D x z i (j+1) := by
  obtain ⟨w,old⟩ := write a hi hj r
  have low := a.low
  have space := a.room
  refine ⟨_,straight y cell,⟨?_,?_⟩,r.atRow,congrArg Nat.succ r.atCol,r.base,r.left,r.rowPtr,
    congrArg Nat.succ r.cursor,congrArg Nat.succ r.colPtr,congrArg Nat.succ r.coeff,
    congrArg Nat.succ r.product,congrArg Nat.succ r.dest,?_,?_,?_⟩
  · intro k safe
    unfold Free at safe
    simp only [cell,after,act,setI,setF,put,show k≠11 by omega,show k≠16 by omega,
      show k≠17 by omega,show k≠18 by omega,show k≠19 by omega,show k≠20 by omega,
      show k≠21 by omega,ite_false]
    exact r.index k safe
  · intro k pos lt
    have := a.dim
    exact (old k pos (by unfold Outside at lt;omega)).trans (r.stable k pos lt)
  · intro u hu v hv
    have before := earlier x hu hv
    rw [old _ (by omega) (by omega)]
    exact r.done u hu v hv
  · intro k hk
    rw [old _ (by omega) (by omega)]
    exact r.row k hk
  · intro k hk
    by_cases eq : k=j
    · subst k;exact w
    rw [old _ (by omega) (by omega)]
    exact r.current k (by omega)

theorem execute (a : Input s N D x) (hi : i<N) (r : StencilBuild.Fill s N D x y i N) :
    ∃ z, Runs publish y z (4+(N*(10+2)+1)) ∧ Filled s N D x z i N := by
  obtain ⟨w,e,p⟩ := prepare r
  obtain ⟨z,g,f⟩ := iterate (i:=11) (j:=0) (n:=N) (k:=10) (body:=block cell)
    (fun j u => Filled s N D x u i j) p
    (fun _ hj _ h => ⟨by rw [h.atCol,h.index _ (Or.inl (by decide)),a.dim];exact hj,
      step a hi hj h⟩)
    (fun _ h => by
      rw [h.atCol,h.index _ (Or.inl (by decide)),a.dim]
      exact Nat.le_refl _)
  exact ⟨z,e.seq g,f⟩

#print axioms write
#print axioms execute
end StencilEmit
