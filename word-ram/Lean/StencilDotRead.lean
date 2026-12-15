import StencilCode
import StencilFactors

/-! A fixed-code query reads one buffered dot product in O(width).
The contiguous left row and strided right column have different
address layouts. The strided column is traversed through a read-only
successor at each physical address, not by iterating all intervening
columns. Indices and field values occupy separate tapes. -/
namespace StencilDotRead
open Lean.Grind StencilCode ParityMachine ParityCode ParityRectRun
open RollCode (Tape setF setI pack)

def init : List Atom := [.set 10 0,.set 11 1]
def lap : List Atom := [.mul 7 8,.store 11 11,.inc 7,.get 8 8,.inc 10]
def cmd := block init ;;ₜ .loop 10 9 (block lap)
def cost (w : Nat) := 7*w+3

variable {F : Type} [Field F] [DecidableEq F]

def sum (v : Nat → F) : Nat → F
  | 0 => 0
  | k+1 => sum v k + v k

structure Input (x : Tape F) (w : Nat) (L R : Nat → F) (right : Nat → Nat) : Prop where
  start : x.ix 8=right 0
  cap : x.ix 9=w
  leftSafe : 2≤x.ix 7
  rightSafe : ∀ k<w, 13≤right k
  next : ∀ k<w, x.ix (right k)=right (k+1)
  left : ∀ k<w, x.mem (x.ix 7+k)=L k
  value : ∀ k<w, x.mem (right k)=R k

structure State (x y : Tape F) (w : Nat) (L R : Nat → F)
    (right : Nat → Nat) (seed : F) (k : Nat) : Prop where
  left : y.ix 7=x.ix 7+k
  rightAt : y.ix 8=right k
  cap : y.ix 9=w
  count : y.ix 10=k
  acc : y.ix 11=1
  result : y.mem 1=seed+sum (fun l => L l*R l) k
  addresses : ∀ i, i<7 ∨ 12≤i → y.ix i=x.ix i
  memory : ∀ i, 2≤i → y.mem i=x.mem i

variable {x y : Tape F} {L R : Nat → F} {right : Nat → Nat} {w k : Nat}

omit [DecidableEq F] in
theorem initialized (p : Input x w L R right) : State x (after x init) w L R right (x.mem 1) 0 := by
  refine ⟨?_,?_,?_,rfl,rfl,?_,?_,?_⟩
  · simp [init,after,act,setI,put]
  · simpa [init,after,act,setI,put] using p.start
  · simpa [init,after,act,setI,put] using p.cap
  · simp [init,after,act,setI,sum,Semiring.add_zero]
  · intro i hi
    simp [init,after,act,setI,put,show i≠10 by omega,show i≠11 by omega]
  · intros; rfl

omit [DecidableEq F] in
theorem step (p : Input x w L R right) (lt : k<w)
    (h : State x y w L R right (x.mem 1) k) :
    State x (after y lap) w L R right (x.mem 1) (k+1) := by
  have addr := p.rightSafe k lt
  have ls := p.leftSafe
  have Lk : y.mem (y.ix 7)=L k := by rw [h.left,h.memory _ (by omega),p.left k lt]
  have Rk : y.mem (y.ix 8)=R k := by rw [h.rightAt,h.memory _ (by omega),p.value k lt]
  have n : y.ix (right k)=right (k+1) := (h.addresses _ (Or.inr (by omega))).trans (p.next k lt)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [lap,after,act,setI,setF,put,h.left,Nat.add_assoc]
  · simp [lap,after,act,setI,setF,put,h.rightAt,n,show right k≠7 by omega]
  · simp [lap,after,act,setI,setF,put,h.cap]
  · simp [lap,after,act,setI,setF,put,h.count]
  · simp [lap,after,act,setI,setF,put,h.acc]
  · simp [lap,after,act,setI,setF,put,h.acc,Lk,Rk,h.result,sum]
    grind
  · intro i hi
    simpa [lap,after,act,setI,setF,put,show i≠7 by omega,show i≠8 by omega,
      show i≠10 by omega] using h.addresses i hi
  · intro i hi
    simpa [lap,after,act,setI,setF,put,h.acc,show i≠0 by omega,show i≠1 by omega]
      using h.memory i hi

theorem execute (p : Input x w L R right) :
    ∃ y, Runs cmd x y (cost w) ∧ State x y w L R right (x.mem 1) w := by
  obtain ⟨y,e,h⟩ := iterate (i:=10) (j:=9) (n:=w) (k:=5) (body:=block lap)
    (fun k y => State x y w L R right (x.mem 1) k) (initialized p)
    (fun k lt z r => ⟨by rw [r.count,r.cap]; exact lt,after z lap,straight z lap,step p lt r⟩)
    (fun z r => by rw [r.count,r.cap]; exact Nat.le_refl _)
  exact ⟨y,((straight x init).seq e).mono (by simp [init,cost];omega),h⟩

variable {P : Type} [IntModule P] [LE P] [DecidableLE P]

theorem machine (p : Input x w L R right)
    (sc : Scalars P) (u : ParityCode.Input F P) (ctrl : Ctrl F P) (front back : Program) :
    ∃ y j, Segment (code (front++emit cmd front.length++back) sc u)
      (pack ctrl x front.length) (pack ctrl y (front.length+size cmd)) j ∧
      j≤cost w ∧ y.mem 1=x.mem 1+sum (fun k => L k*R k) w ∧
      (∀ i, i<7 ∨ 12≤i → y.ix i=x.ix i) ∧ ∀ i, 2≤i → y.mem i=x.mem i := by
  obtain ⟨y,e,h⟩ := execute p
  obtain ⟨j,g,r⟩ := bounded sc u e ctrl front back
  exact ⟨y,j,g,r,h.result,h.addresses,h.memory⟩

#print axioms machine
end StencilDotRead
