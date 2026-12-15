import StencilPullLoop
import StencilGather

/-!
The two concrete retirement banks. The origin and retiring handle
are retained by StencilGather.  Left slot owners are compared by
physical row address, right slots by the descriptor stored at C+i.
Their zero-weight identity encodings obey the same tests as active
slots, even if several slots point to the same owner.
-/
namespace StencilPullBank
open Lean.Grind ParityMachine StencilCode StencilModel StencilPull StencilPullLoop
  StencilRankLayout StencilIndexState StencilPort
open RollCode (Tape setI)
open FiveStore (Store Sparse)
open TensorBlocks (Table)

variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F}
  {s : Store F} {col : Bool} {d i N w D : Nat} {t : Table}

def lhs (t : Table) (N D d : Nat) (x : Tape F) : Bank :=
  let H := header t
  ⟨x.ix (H+2),x.ix (H+4),x.ix 2+N,D+2,x.ix (H+1)+d*N,fun i => x.ix (H+1)+i*N⟩
def rhs (t : Table) (N D d : Nat) (x : Tape F) : Bank :=
  let H := header t
  ⟨x.ix (H+3),x.ix (H+5),x.ix 2+N,x.ix (H+6),D+d*9+7,fun i => x.ix (H+6)+i⟩
def bank (t : Table) (N D d : Nat) (col : Bool) (x : Tape F) :=
  if col then rhs t N D d x else lhs t N D d x
def side (s : Store F) (col : Bool) := if col then s.right else s.left

omit [DecidableEq F] in
theorem left (p : Live t s N w x) (q : Indexed t N w D x)
    (d : Nat) (zero : x.mem 0=0) : Input (lhs t N D d x) false N d s.left x := by
  have lo := (headroom t).1
  have l := p.free
  have r := p.apart
  have dl := q.eligible.1
  have dr := q.eligible.2.1
  have al := p.order.base
  have la := p.order.left
  have rr := p.order.right
  have uv := p.factors.leftSpace
  have hn := Nat.lt_of_lt_of_le p.positive p.narrow
  refine ⟨p.factors.dim,by simp only [lhs];omega,by simp only [lhs];omega,
    by simp only [lhs];omega,zero,fun _ h => (p.leftCoeff _ h).2.2,p.rows,?_,?_,?_,?_⟩
  · intros;simp only [lhs];omega
  · intros;simp only [lhs,spot];omega
  · intro i _
    simp only [probe,lhs,Bool.false_eq_true,ite_false,Nat.add_left_cancel_iff]
    exact ⟨fun eq => Nat.eq_of_mul_eq_mul_right hn eq,fun eq => by rw [eq]⟩
  intro i hi
  have e : x.ix (D+i*9+2)=x.ix (header t+1)+i*N := (q.built.nodes i hi).base
  simp only [locate,lhs,spot,stride,Bool.false_eq_true,ite_false,show D+2+i*9=D+i*9+2 by omega,e]

omit [DecidableEq F] in
theorem right (p : Live t s N w x) (q : Indexed t N w D x)
    (d : Nat) (zero : x.mem 0=0) : Input (rhs t N D d x) true N d s.right x := by
  have lo := (headroom t).1
  have l := p.free
  have r := p.apart
  have dl := q.eligible.1
  have dr := q.eligible.2.1
  have al := p.order.base
  have la := p.order.left
  have rr := p.order.right
  have uv := p.factors.leftSpace
  have hn := Nat.lt_of_lt_of_le p.positive p.narrow
  have ca : x.ix (header t+1)<x.ix (header t+6) := by simpa using (p.base 0 hn 0 hn).2.1
  refine ⟨p.factors.dim,by simp only [rhs];omega,by simp only [rhs];omega,
    by simp only [rhs];omega,zero,fun _ h => (p.rightCoeff _ h).2.2,p.cols,?_,?_,?_,?_⟩
  · intros;simp only [rhs];omega
  · intros;simp only [rhs,spot];omega
  · intro i hi
    have e : x.ix (x.ix (header t+6)+src s.right i)=D+src s.right i*9+7 :=
      (q.built.nodes _ (p.right i hi)).cache
    simp only [probe,rhs,ite_true,e]
    omega
  intro i _
  simp [locate,rhs,spot,stride]

def seed (t : Table) (col : Bool) : List Atom :=
  let H := header t
  if col then
    [.mov 12 (H+3),.mov 13 (H+5),.mov 15 7,.mov 18 (H+6),.set 19 0,
     .inc 20,.inc 20,.inc 20,.inc 20,.inc 20,.inc 20,.inc 20]
  else
    [.mov 12 (H+2),.mov 13 (H+4),.mov 15 7,.mov 18 21,.inc 18,.inc 18,.set 19 0,
     .inc 20,.inc 20,.get 20 20]

structure Args (N D d : Nat) (x : Tape F) : Prop where
  zero : x.mem 0=0
  out : x.ix 7=x.ix 2+N
  target : x.ix 20=D+d*9
  origin : x.ix 21=D

theorem start (col : Bool) (q : Indexed t N w D x) (hd : d<N) (a : Args N D d x) :
    ∃ y, Runs (block (seed t col)) x y 12 ∧ At (bank t N D d col x) col 0 y ∧
      y.mem=x.mem ∧ ∀ k, Base k → y.ix k=x.ix k := by
  have lo := StencilQuiet.low t
  have lb : 22≤D := q.built.loD
  have e : x.ix (D+d*9+2)=x.ix (header t+1)+d*N := (q.built.nodes d hd).base
  refine ⟨_,(straight x _).mono (by cases col <;> simp [seed]),?_,?_,?_⟩
  · cases col <;> constructor
    all_goals
      simp [seed,after,act,setI,put,bank,lhs,rhs,spot,a.out,a.origin,a.target,Nat.reduceEqDiff]
      all_goals grind
  · cases col <;> rfl
  intro k h
  unfold Base at h
  cases col <;> simp [seed,after,act,setI,put,show k≠12 by omega,show k≠13 by omega,
    show k≠15 by omega,show k≠18 by omega,show k≠19 by omega,show k≠20 by omega]

omit [DecidableEq F] in
theorem transfer {b : Bank} {m : Sparse F} (p : Input b col N d m x) (e : y.mem=x.mem)
    (f : ∀ k, Base k → y.ix k=x.ix k) : Input b col N d m y := by
  have := p.hi
  refine ⟨(f _ (by unfold Base;decide)).trans p.dim,p.lo,p.hi,p.room,by rw [e,p.zero],
    by rw [e];exact p.weight,fun _ h => (f _ (by unfold Base;omega)).trans (p.owners _ h),
    p.high,p.cur,?_,?_⟩
  · intro i hi
    have := p.high i hi
    unfold probe
    rw [f _ (by unfold Base;omega)]
    exact p.test i hi
  intro i hi
  have := p.cur i hi
  unfold locate
  rw [f _ (by unfold Base;omega)]
  exact p.self i hi

def cmd (t : Table) (col : Bool) := block (seed t col) ;;ₜ StencilPullLoop.cmd col
def fee (N : Nat) := 12+StencilPullLoop.cost N

theorem run (col : Bool) (p : Live t s N w x) (q : Indexed t N w D x) (hd : d<N)
    (a : Args N D d x) :
    ∃ y, Runs (cmd t col) x y (fee N) ∧ Result (bank t N D d col x) N d (side s col) x y := by
  have input : Input (bank t N D d col x) col N d (side s col) x := by
    cases col
    · exact left p q d a.zero
    exact right p q d a.zero
  obtain ⟨z,e,h,m,f⟩ := start col q hd a
  obtain ⟨y,g,r⟩ := StencilPullLoop.run (transfer input m f) h
  exact ⟨y,e.seq g,fun _ h l => (r.fixed _ h l).trans (f _ h),
    fun k l u => (r.stable _ l u).trans (congrFun m k),r.weights,r.owners,r.output⟩

#print axioms left
#print axioms right
#print axioms start
#print axioms run
end StencilPullBank
