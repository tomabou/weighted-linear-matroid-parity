import RollWalk
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Linear-cost per level row-major ↔ digit-major conversion. No index
addition, multiplication, division, lookup, stride or permutation
primitive is needed in the target machine.  A depth-zero input is
permitted (it is already in both layouts).
-/
namespace RollLayoutCode
open Lean.Grind RollCode RollBlocks RollPass RollSwap RollGauge

variable {F : Type} [Field F] [DecidableEq F] {x : Tape F} {a b N h : Nat}

def unit (a b : Nat) :=
  (b+3)+(a*b+3)+RollPermute.factor b+RollPermute.factor a+15

def factor (a b : Nat) := (b+10)+(a*b+10)+unit a b
def fee (a b h : Nat) := factor a b*(h+1)*(a*b)^h

theorem one (a b : Nat) (pos : 0<N) :
    RollPass.price a b N + 2 ≤ unit a b*N ∧ 2 ≤ unit a b*N := by
  unfold RollPass.price RollGauge.changeCost RollGauge.charge RollSwap.cost unit
  rw [Nat.mul_comm N (b+3),Nat.mul_comm N (a*b+3)]
  simp only [Nat.add_mul]
  omega

theorem bound (pa : 0<a) (pb : 0<b) (h : Nat) : RollWalk.cost a b h ≤ fee a b h := by
  have le := Nat.mul_le_mul_left ((b+10)*(h+1))
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left b pa) h)
  obtain ⟨step,room⟩ := one a b (Nat.pow_pos (n:=h) (Nat.mul_pos pa pb))
  have lim := Nat.mul_le_mul_left h step
  have eq : unit a b*(h+1)*(a*b)^h = h*(unit a b*(a*b)^h) + unit a b*(a*b)^h := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one]
    ac_rfl
  unfold RollWalk.cost RollWalk.loopCost beginCost fee factor
  rw [Nat.add_mul _ (unit a b),Nat.add_mul _ (unit a b*_),
    Nat.add_mul _ (a*b+10),Nat.add_mul _ ((a*b+10)*_),eq]
  omega

def pack (a b : Nat) := RollWalk.cmd false a b
def unpack (a b : Nat) := RollWalk.cmd true a b

theorem forward (pa : 0<a) (pb : 0<b) (s : Vector x ((a*b)^h)) (depth : x.ix 10=h) :
    ∃ y, Runs (pack a b) x y (fee a b h) ∧ Saved x y ∧ Vector y ((a*b)^h) ∧
      ∀ i, i<a^h → ∀ j, j<b^h →
        y.mem (y.ix 0+addr a b h (i,j)) = x.mem (x.ix 0+i*b^h+j) := by
  obtain ⟨y,e,r,v,m⟩ := RollWalk.execute false pa pb s depth
  refine ⟨y,e.mono (bound pa pb h),r,v,?_⟩
  intro i hi j hj
  have l : y.mem (y.ix 0+RollOrder.pack a b 0 h i j) =
      x.mem (x.ix 0+RollOrder.pack a b h 0 i j) := m i j
  rw [RollOrder.finish,RollOrder.start hi hj,←Nat.add_assoc] at l
  exact l

theorem backward (pa : 0<a) (pb : 0<b) (s : Vector x ((a*b)^h)) (depth : x.ix 10=h) :
    ∃ y, Runs (unpack a b) x y (fee a b h) ∧ Saved x y ∧ Vector y ((a*b)^h) ∧
      ∀ i, i<a^h → ∀ j, j<b^h →
        y.mem (y.ix 0+i*b^h+j) = x.mem (x.ix 0+addr a b h (i,j)) := by
  obtain ⟨y,e,r,v,m⟩ := RollWalk.execute true pa pb s depth
  refine ⟨y,e.mono (bound pa pb h),r,v,?_⟩
  intro i hi j hj
  have l : y.mem (y.ix 0+RollOrder.pack a b h 0 i j) =
      x.mem (x.ix 0+RollOrder.pack a b 0 h i j) := m i j
  rw [RollOrder.finish,RollOrder.start hi hj,←Nat.add_assoc] at l
  exact l

#print axioms bound
#print axioms forward
#print axioms backward
end RollLayoutCode
