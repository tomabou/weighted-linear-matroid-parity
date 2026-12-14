import StencilModel

/-! Fill one reusable row cache with L·A, using exactly one selected
row read and one base read per entry. -/
namespace StencilBuild
open Lean.Grind ParityMachine StencilModel StencilCode
open RollCode (Tape setI setF)
open FiveStore (Store)

def init : List Atom := [.set 10 0,.mov 12 1,.mov 13 4,.mov 14 6,.mov 20 2,.mov 21 9]
def setup : List Atom := [.set 11 0,.mov 16 8,.get 15 14]
def cell : List Atom := [.mul 13 15,.store 16 12,.inc 11,.inc 12,.inc 15,.inc 16]
def build := block setup ;;ₜ .loop 11 0 (block cell)

variable {F : Type} [Field F] [DecidableEq F] {s : Store F} {x y : Tape F} {N D i j : Nat}

structure Fill (s : Store F) (N D : Nat) (x y : Tape F) (i j : Nat) : Prop extends Static x y where
  atRow : y.ix 10=i
  atCol : y.ix 11=j
  base : y.ix 12=x.ix 1+i*N+j
  coeff : y.ix 13=x.ix 4+i
  selector : y.ix 14=x.ix 6+i
  source : y.ix 15=x.ix 1+src s.left i*N+j
  cursor : y.ix 16=x.ix 8+j
  product : y.ix 20=x.ix 2+i*D
  dest : y.ix 21=x.ix 9+i*N
  done : Done s N x y i
  row : ∀ k, k<j → y.mem (x.ix 8+k)=cache s i k

theorem start (x : Tape F) (s : Store F) (N D : Nat) :
    ∃ y, Runs (block init) x y 6 ∧ Row s N D x y 0 := by
  refine ⟨_,straight x init,⟨?_,fun _ _ _ => rfl⟩,rfl,?_,rfl,rfl,?_,?_,fun _ hi => by omega⟩
  · intro k safe
    unfold Free at safe
    simp only [init,after,act,setI,put]
    grind
  all_goals simp [init,after,act,setI,put]

theorem prepare (a : Input s N D x) (hi : i<N) (r : Row s N D x y i) :
    ∃ z, Runs (block setup) y z 3 ∧ Fill s N D x z i 0 := by
  have cursor := r.index 8 (by unfold Free;decide)
  have guard : 22≤x.ix 6+i := Nat.le_trans a.lptr (Nat.le_add_right _ _)
  refine ⟨_,straight y setup,⟨?_,r.stable⟩,r.atRow,rfl,r.base,r.coeff,r.selector,?_,cursor,
    r.product,r.dest,r.done,fun _ hk => by omega⟩
  · intro k safe
    unfold Free at safe
    simp only [setup,after,act,setI,put,show k≠11 by omega,show k≠15 by omega,
      show k≠16 by omega,ite_false]
    exact r.index k safe
  · simp only [setup,after,act,setI,put,ite_true,show y.ix 14 = x.ix 6+i from r.selector,
      Nat.add_zero]
    have u : x.ix 6+i≠11 := by omega
    have v : x.ix 6+i≠16 := by omega
    simp [u,v,r.index _ (Or.inr guard),a.rows i hi]

omit [DecidableEq F] in
theorem write (a : Input s N D x) (hi : i<N) (hj : j<N) (r : Fill s N D x y i j) :
    (after y cell).mem (x.ix 8+j)=cache s i j ∧
      ∀ k, 0<k → k≠x.ix 8+j → (after y cell).mem k=y.mem k := by
  have base : y.mem (y.ix 12)=s.base i j := by
    rw [r.base];exact r.toStatic.read (a.base i hi j hj)
  have selected : y.mem (y.ix 15)=s.base (src s.left i) j := by
    rw [r.source];exact r.toStatic.read (a.base _ (a.left i hi) j hj)
  have coeff : y.mem (y.ix 13)=wt s.left i := by
    rw [r.coeff];exact r.toStatic.read (a.leftCoeff i hi)
  have nz : y.ix 12≠0 := by rw [r.base];exact Nat.ne_of_gt (a.base i hi j hj).1
  constructor
  · simp only [cell,after,act,setI,setF,put,r.cursor,ite_true,nz,ite_false,cache,base,selected,coeff]
  · intro k pos ne
    simp only [cell,after,act,setI,setF,put,r.cursor,ne,show k≠0 by omega,ite_false]

theorem step (a : Input s N D x) (hi : i<N) (hj : j<N) (r : Fill s N D x y i j) :
    ∃ z, Runs (block cell) y z 6 ∧ Fill s N D x z i (j+1) := by
  obtain ⟨w,old⟩ := write a hi hj r
  have low := a.low
  have space := a.room
  refine ⟨_,straight y cell,⟨?_,?_⟩,r.atRow,?_,?_,r.coeff,r.selector,?_,?_,
    r.product,r.dest,?_,?_⟩
  · intro k safe
    unfold Free at safe
    simp only [cell,after,act,setI,setF,put,show k≠11 by omega,show k≠12 by omega,
      show k≠15 by omega,show k≠16 by omega,ite_false]
    exact r.index k safe
  · intro k pos lt
    have := a.dim
    exact (old k pos (by unfold Outside at lt;omega)).trans (r.stable k pos lt)
  · exact congrArg Nat.succ r.atCol
  · exact congrArg Nat.succ r.base
  · exact congrArg Nat.succ r.source
  · exact congrArg Nat.succ r.cursor
  · intro u hu v hv
    rw [old _ (by omega) (by omega)]
    exact r.done u hu v hv
  · intro k hk
    by_cases eq : k=j
    · subst k;exact w
    rw [old _ (by omega) (by omega)]
    exact r.row k (by omega)

theorem execute (a : Input s N D x) (hi : i<N) (r : Row s N D x y i) :
    ∃ z, Runs build y z (3+(N*(6+2)+1)) ∧ Fill s N D x z i N := by
  obtain ⟨w,e,p⟩ := prepare a hi r
  obtain ⟨z,g,f⟩ := iterate (i:=11) (j:=0) (n:=N) (k:=6) (body:=block cell)
    (fun j u => Fill s N D x u i j) p
    (fun _ hj _ h => ⟨by rw [h.atCol,h.index _ (Or.inl (by decide)),a.dim];exact hj,
      step a hi hj h⟩)
    (fun _ h => by
      rw [h.atCol,h.index _ (Or.inl (by decide)),a.dim]
      exact Nat.le_refl _)
  exact ⟨z,e.seq g,f⟩

#print axioms start
#print axioms write
#print axioms execute
end StencilBuild
