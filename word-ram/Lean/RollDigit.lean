import RollLayer
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Primitive stable digit movement.  An address has three digits of
radices P, B, Q. One pass at each of the B *fixed* middle digits
can transpose P and B while traversing each run of Q entries in order.
The direction bit, too, is a compile-time parameter.  In particular Q
need not be a machine constant and is never added to an index for free.
-/
namespace RollDigit
open Lean.Grind ParityMachine RollCode RollLoops

def span (p b q : Nat) := p*(b*q)
def flat (b q i j k : Nat) := i*(b*q)+j*q+k
def slot (rev : Bool) (p b q i j k : Nat) :=
  if rev then flat p q j i k else flat b q i j k

variable {i j k l m n p b q : Nat} {rev : Bool}

theorem index_lt (hi : i<p) (hj : j<b) (hk : k<q) :
    flat b q i j k < span p b q := by
  rw [flat,Nat.add_assoc]
  exact RollLayer.address hi (RollLayer.address hj hk)

theorem slot_lt (rev : Bool) (hi : i<p) (hj : j<b) (hk : k<q) :
    slot rev p b q i j k < span p b q := by
  cases rev
  · exact index_lt hi hj hk
  · rw [span,Nat.mul_left_comm]
    exact index_lt hj hi hk

theorem split (hk : k<q) (hn : n<q) (eq : i*q+k = l*q+n) : i=l ∧ k=n := by
  have le : i≤l := by
    apply Nat.le_of_not_gt
    intro h
    have a := Nat.mul_le_mul_right q h
    rw [Nat.succ_mul] at a
    omega
  have ge : l≤i := by
    apply Nat.le_of_not_gt
    intro h
    have a := Nat.mul_le_mul_right q h
    rw [Nat.succ_mul] at a
    omega
  have same : i=l := by omega
  subst l
  exact ⟨rfl,Nat.add_left_cancel eq⟩

theorem inject (hj : j<b) (hk : k<q) (hm : m<b) (hn : n<q)
    (eq : flat b q i j k = flat b q l m n) : i=l ∧ j=m ∧ k=n := by
  simp only [flat,Nat.add_assoc] at eq
  obtain ⟨r,w⟩ := split (RollLayer.address hj hk) (RollLayer.address hm hn) eq
  exact ⟨r,split hk hn w⟩

theorem slot_inj (hi : i<p) (hj : j<b) (hk : k<q) (hl : l<p) (hm : m<b) (hn : n<q)
    (eq : slot rev p b q i j k = slot rev p b q l m n) : i=l ∧ j=m ∧ k=n := by
  cases rev
  · exact inject hj hk hm hn eq
  · obtain ⟨u,v,w⟩ := inject hi hk hl hn eq
    exact ⟨v,u,w⟩

def reg (rev : Bool) : Nat := if rev then 6 else 5
def start (rev : Bool) : Nat := if rev then 2 else 0
def other (rev : Bool) : Nat := if rev then 0 else 2

def send (rev : Bool) :=
  .atom (.load 1 (reg rev)) ;;ₛ .atom (.store (reg (!rev)) 1) ;;ₛ
    .atom (.inc 4) ;;ₛ .atom (.inc 5) ;;ₛ .atom (.inc 6) ;;ₛ .atom (.inc 7)

def skipBody (d : Nat) :=
  (bump 4 d ;;ₛ bump 5 d) ;;ₛ .atom (.inc 7)

def skipBy (d : Nat) :=
  .atom (.set 7 0) ;;ₛ .loop 7 3 (skipBody d)

def moveRun (rev : Bool) := .atom (.set 7 0) ;;ₛ .loop 7 3 (send rev)

variable {F : Type} [Field F] [DecidableEq F] {x y : Tape F}

def Free (i : Nat) := i<4 ∨ 8≤i

structure Sent (x : Tape F) (rev : Bool) (y : Tape F) : Prop where
  index : ∀ i, Free i → y.ix i=x.ix i
  mark : y.ix 4=x.ix 4+1
  natural : y.ix 5=x.ix 5+1
  front : y.ix 6=x.ix 6+1
  tick : y.ix 7=x.ix 7+1
  saved : ∀ i, i≠1 → i≠x.ix (reg (!rev)) → y.mem i=x.mem i
  sent : y.mem (x.ix (reg (!rev)))=x.mem (x.ix (reg rev))

theorem send_ok (rev : Bool) (zero : x.mem 0=0) :
    ∃ y, Runs (send rev) x y 6 ∧ Sent x rev y := by
  refine ⟨_,(Runs.atom _ (.load 1 (reg rev))).seq
    ((Runs.atom _ (.store (reg (!rev)) 1)).seq ((Runs.atom _ (.inc 4)).seq
    ((Runs.atom _ (.inc 5)).seq ((Runs.atom _ (.inc 6)).seq (Runs.atom _ (.inc 7)))))),
    ?_,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro i hi
    unfold Free at hi
    simp only [act,setI,setF,put,show i≠7 by omega,show i≠6 by omega,show i≠5 by omega,
      show i≠4 by omega,if_false]
  · intro i ha hb
    simp only [act,setI,setF,put,ha,hb,if_false]
  · simp [act,setI,setF,put,zero,Semiring.add_zero]

structure Skip (x : Tape F) (d t : Nat) (y : Tape F) : Prop where
  index : ∀ i, Free i → y.ix i=x.ix i
  mark : y.ix 4=x.ix 4+t*d
  natural : y.ix 5=x.ix 5+t*d
  front : y.ix 6=x.ix 6
  tick : y.ix 7=t
  mem : y.mem=x.mem

theorem skip_step {d t : Nat} (h : Skip x d t y) :
    ∃ z, Runs (skipBody d) y z (d+d+1) ∧ Skip x d (t+1) z := by
  refine ⟨_,((incs y 4 d).seq (incs _ 5 d)).seq (Runs.atom _ (.inc 7)),
    ?_,?_,?_,?_,?_,h.mem⟩
  · intro i hi
    unfold Free at hi
    simp only [act,setI,put,show i≠7 by omega,show i≠5 by omega,show i≠4 by omega,if_false]
    exact h.index i hi
  all_goals simp [act,setI,put,h.mark,h.natural,h.front,h.tick,Nat.succ_mul,Nat.add_assoc]

theorem skip_ok (x : Tape F) (d q : Nat) (eq : x.ix 3=q) :
    ∃ y, Runs (skipBy d) x y (1+(q*(d+d+1+2)+1)) ∧ Skip x d q y := by
  have h : Skip x d 0 (act x (.set 7 0)) := by
    refine ⟨?_,by simp [act,setI,put],by simp [act,setI,put],rfl,rfl,rfl⟩
    intro i hi
    unfold Free at hi
    simp only [act,setI,put,show i≠7 by omega,if_false]
  obtain ⟨y,e,r⟩ := iterate (i:=7) (j:=3) (body:=skipBody d) (n:=q) (k:=d+d+1)
    (Skip x d) h
    (fun _ hi _ inv => ⟨by rw [inv.tick,inv.index _ (Or.inl (by decide)),eq];exact hi,
      skip_step inv⟩)
    (fun _ inv => by rw [inv.tick,inv.index _ (Or.inl (by decide)),eq];exact Nat.le_refl _)
  exact ⟨y,(Runs.atom _ _).seq e,r⟩

#print axioms slot_lt
#print axioms slot_inj
#print axioms send_ok
#print axioms skip_ok
end RollDigit
