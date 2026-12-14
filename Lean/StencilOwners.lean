import StencilBanks
import RollTally

/-!
Return every owner pointer to the identity. Only the index tape is
modified. A dynamic, scalar N-step traversal advances the current base
row by N, so producing all row pointers really costs quadratic time.
The right selectors advance in the one-row cache at unit stride.
-/
namespace StencilOwners
open Lean.Grind ParityMachine StencilCode
open RollCode (Tape setI)

def init (d : Nat) : List Atom :=
  [.set 0 0,.mov 1 17,.mov 3 2,.mov 6 (d+4),.mov 7 (d+5)]
def send : List Atom := [.save 6 1,.save 7 3,.inc 0,.inc 3,.inc 6,.inc 7]
def body (d : Nat) := block send ;;ₜ .part (RollTally.tally 1 d 1)
def cmd (d : Nat) := block (init d) ;;ₜ .loop 0 d (body d)
def fee (N : Nat) := 5+(N*((6+(N*(1+3)+2))+2)+1)

variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F}
  {i j d N L R : Nat}

def Free (L R N i : Nat) :=
  (i=2 ∨ 8≤i) ∧ (i<L ∨ L+N≤i) ∧ (i<R ∨ R+N≤i)

structure Header (x : Tape F) (d N L R : Nat) : Prop where
  big : 22≤d
  left : d+8≤L
  apart : L+N≤R
  dim : x.ix d=N
  lp : x.ix (d+4)=L
  rp : x.ix (d+5)=R

structure Progress (x y : Tape F) (N L R i : Nat) : Prop where
  mem : y.mem=x.mem
  fixed : ∀ j, Free L R N j → y.ix j=x.ix j
  count : y.ix 0=i
  base : y.ix 1=x.ix 17+i*N
  cache : y.ix 3=x.ix 2+i
  left : y.ix 6=L+i
  right : y.ix 7=R+i
  rows : ∀ j, j<i → y.ix (L+j)=x.ix 17+j*N
  cols : ∀ j, j<i → y.ix (R+j)=x.ix 2+j

theorem start (e : Header x d N L R) :
    ∃ y, Runs (block (init d)) x y 5 ∧ Progress x y N L R 0 := by
  have := e.big
  refine ⟨_,straight x _,rfl,?_,rfl,?_,rfl,?_,?_,fun _ hi => by omega,fun _ hi => by omega⟩
  · intro k safe
    unfold Free at safe
    simp only [init,after,act,setI,put]
    grind
  · simp [init,after,act,setI,put]
  all_goals
    simp only [init,after,act,setI,put,ite_true,Nat.add_zero]
    have := e.lp
    have := e.rp
    grind

structure Written (x y : Tape F) : Prop where
  mem : y.mem=x.mem
  fixed : ∀ j, j≠0 → j≠3 → j≠6 → j≠7 → j≠x.ix 6 → j≠x.ix 7 → y.ix j=x.ix j
  count : y.ix 0=x.ix 0+1
  cache : y.ix 3=x.ix 3+1
  left : y.ix 6=x.ix 6+1
  right : y.ix 7=x.ix 7+1
  row : y.ix (x.ix 6)=x.ix 1
  col : y.ix (x.ix 7)=x.ix 3

theorem write (lo : 22≤x.ix 6) (hi : x.ix 6<x.ix 7) :
    ∃ y, Runs (block send) x y 6 ∧ Written x y := by
  refine ⟨_,straight x _,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [send,after,act,setI,put,ite_true]
    intros
    grind

theorem step (e : Header x d N L R) (hi : i<N) (p : Progress x y N L R i) :
    ∃ z, Runs (body d) y z (6+(N*(1+3)+2)) ∧ Progress x z N L R (i+1) := by
  have big := e.big
  have le := e.left
  have away := e.apart
  have left := p.left
  have right := p.right
  obtain ⟨w,g,u⟩ := write (show 22≤y.ix 6 by omega) (by omega)
  have const : w.ix d=N := by
    rw [u.fixed _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      p.fixed _ (by unfold Free;omega),e.dim]
  obtain ⟨z,h,q⟩ := RollTally.run w (by decide : 1≠4) (by omega : d≠4) (by omega) 1
  rw [const] at h q
  refine ⟨z,g.seq (part h),q.mem.trans (u.mem.trans p.mem),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j safe
    unfold Free at safe
    rw [q.fixed _ (by omega) (by omega),
      u.fixed _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact p.fixed _ safe
  · rw [q.fixed _ (by decide) (by decide),u.count,p.count]
  · rw [q.acc,Nat.mul_one,u.fixed _ (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega),p.base,Nat.succ_mul,Nat.add_assoc]
  · rw [q.fixed _ (by decide) (by decide),u.cache,p.cache,Nat.add_assoc]
  · rw [q.fixed _ (by decide) (by decide),u.left,p.left,Nat.add_assoc]
  · rw [q.fixed _ (by decide) (by decide),u.right,p.right,Nat.add_assoc]
  · intro j hj
    rw [q.fixed _ (by omega) (by omega)]
    by_cases same : j=i
    · subst j;rw [←left,u.row,p.base]
    rw [u.fixed _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact p.rows _ (by omega)
  · intro j hj
    rw [q.fixed _ (by omega) (by omega)]
    by_cases same : j=i
    · subst j;rw [←right,u.col,p.cache]
    rw [u.fixed _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact p.cols _ (by omega)

theorem run (e : Header x d N L R) :
    ∃ y, Runs (cmd d) x y (fee N) ∧ Progress x y N L R N := by
  have big := e.big
  have le := e.left
  have away := e.apart
  have stable : Free L R N d := by unfold Free;omega
  obtain ⟨w,g,p⟩ := start e
  obtain ⟨y,h,q⟩ := iterate (i:=0) (j:=d) (body:=body d) (k:=6+(N*(1+3)+2)) (n:=N)
    (fun i y => Progress x y N L R i) p
    (fun _ lt _ s => ⟨by rw [s.count,s.fixed d stable,e.dim];exact lt,step e lt s⟩)
    (fun _ s => by rw [s.count,s.fixed d stable,e.dim];exact Nat.le_refl _)
  exact ⟨y,g.seq h,q⟩

#print axioms write
#print axioms step
#print axioms run
end StencilOwners
