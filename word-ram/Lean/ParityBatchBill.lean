import ParityBatch

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Width and recursion accounting for known-address copy and repair lists.
The density parameter prices a rectangular product externally.
Final scatter into the whole table is a separate multiplication. -/
namespace ParityBatchBill
open ParityBatch
variable {V : Type}

def width (ps : List (Job V)) :=
  max (ps.flatMap (fun p => (touch p).1)).length (ps.flatMap (fun p => (touch p).2)).length

theorem panel (ps : List (Job V)) : width ps ≤ 2*ps.length := by
  unfold width
  induction ps with
  | nil => simp
  | cons p ps ih =>
    cases p <;> simp only [List.flatMap_cons,touch,List.length_append,List.length_cons,
      List.length_nil] at ih ⊢ <;> omega

def bill (rate : Nat → Nat) : Tree V → Nat
  | .empty => 0
  | .leaf _ => rate 1
  | .join l r =>
    let n := (list l).length + (list r).length
    n * rate n + bill rate l + bill rate r

theorem recursion (rate : Nat → Nat) (ps : List (Job V)) (cap : Nat)
    (le : ∀ n, n ≤ ps.length → rate n ≤ cap)
    (d : Nat) (bound : ps.length ≤ 2^d) :
    bill rate (divide ps) ≤ (d+1)*(ps.length*cap) := by
  induction ps using divide.induct generalizing d with
  | case1 => simp [divide,bill]
  | case2 p ps h =>
    have small : ps = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at h; omega)
    subst ps
    rw [divide,dif_pos h]
    simp only [bill,List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul]
    have a := le 1 (by simp)
    rw [Nat.add_mul,Nat.one_mul]; omega
  | case3 ps h l r =>
    cases d with
    | zero => simp at bound; omega
    | succ d =>
      rw [Nat.pow_succ] at bound
      have a := l (fun n t => le n (by rw [List.length_take] at t; omega)) d
        (by rw [List.length_take]; omega)
      have b := r (fun n t => le n (by rw [List.length_drop] at t; omega)) d
        (by rw [List.length_drop]; omega)
      have len : (ps.take (ps.length / 2)).length + (ps.drop (ps.length / 2)).length =
          ps.length := by rw [List.length_take,List.length_drop]; omega
      rw [divide,dif_neg h,bill,flatten,flatten,len,Nat.succ_mul (d+1)]
      have u := Nat.add_le_add a b
      rw [←Nat.mul_add,←Nat.add_mul,len] at u
      have v := Nat.mul_le_mul_left ps.length (le _ (Nat.le_refl _))
      omega

#print axioms panel
#print axioms recursion
end ParityBatchBill
