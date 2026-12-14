import FiveBoundTensor

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
§7. Cost of block triangular inversion, followed by a bounded number
of matrix products and passes. At each level, all d diagonal blocks
are inverted recursively. The remaining block computations cost at most
a fixed number (depending on d) of products and additions. The proof
concerns the recurrence, not the correctness of a triangularization.
-/
namespace FiveBoundInverse
open FiveBound FiveBoundKernels FiveBoundTensor

variable {n k d r c s t b : Nat}

/-- Local nonrecursive work at side d^h. A single constant may cover
both the multiplication routine and the number of its invocations. -/
def extra (d r c h : Nat) :=
  c * charge d r c h + c * (d^h)^2

def inverse (d r c : Nat) : Nat → Nat
  | 0 => c
  | h+1 => d * inverse d r c h + extra d r c h

def total (d r c h : Nat) := inverse d r c h + extra d r c h

def pivot (d r c n : Nat) := total d r c (depth d n)

def factor (d c : Nat) := c * (c + reserve d c) + c

theorem dense (d r h : Nat) : (d^h)^2 ≤ (major d r)^h := by
  rw [←Nat.pow_mul,Nat.mul_comm h 2,Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_trans (Nat.le_succ _)
    (Nat.le_max_right r _)) h

theorem extra_bound (d r c h : Nat) :
    extra d r c h ≤ major d r ^ h * factor d c := by
  have products := Nat.le_trans (Nat.le_add_right _ _) (recursion d r c h)
  apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left c products)
    (Nat.mul_le_mul_left c (dense d r h)))
  rw [factor,Nat.mul_add _ (c*(c+reserve d c)) c]
  exact Nat.le_of_eq (by rw [Nat.mul_left_comm c (major d r ^ h),Nat.mul_comm c (major d r ^ h)])

theorem inverse_bound (d r c h : Nat) :
    inverse d r c h ≤ major d r ^ h * factor d c := by
  induction h with
  | zero =>
    rw [inverse,Nat.pow_zero,Nat.one_mul,factor]
    exact Nat.le_add_left _ _
  | succ h ih =>
    have le : d + 1 ≤ major d r := Nat.le_trans
      (Nat.succ_le_succ (Nat.le_self_pow (by decide : 2 ≠ 0) d)) (Nat.le_max_right _ _)
    rw [inverse]
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left d ih) (extra_bound d r c h))
    rw [←Nat.succ_mul,Nat.pow_succ,Nat.mul_comm _ (major d r),Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ le

theorem total_bound (d r c h : Nat) :
    total d r c h ≤ major d r ^ h * (factor d c + factor d c) := by
  rw [total,Nat.mul_add]
  exact Nat.add_le_add (inverse_bound d r c h) (extra_bound d r c h)

/-- A bound for an implementation which spends at most the stated
local budgets. M and I may achieve smaller costs at any node. -/
theorem counted_total {M I Z : Nat → Nat}
    (m0 : M 0 ≤ c) (i0 : I 0 ≤ c)
    (mul : ∀ h, M (h+1) ≤ r*M h + c*(d^(h+1))^2)
    (inv : ∀ h, I (h+1) ≤ d*I h + (c*M h + c*(d^h)^2))
    (finish : ∀ h, Z h ≤ I h + (c*M h + c*(d^h)^2)) (h : Nat) :
    Z h ≤ total d r c h := by
  have e (j : Nat) : c*M j + c*(d^j)^2 ≤ extra d r c j :=
    Nat.add_le_add_right (Nat.mul_le_mul_left c (counted m0 mul j)) _
  have bounded (j : Nat) : I j ≤ inverse d r c j := by
    induction j with
    | zero => exact i0
    | succ j ih =>
      rw [inverse]
      exact Nat.le_trans (inv j) (Nat.add_le_add (Nat.mul_le_mul_left d ih) (e j))
  exact Nat.le_trans (finish h) (Nat.add_le_add (bounded h) (e h))

def coeffPivot (d c e : Nat) := d^e*(factor d c + factor d c)

theorem paired (hk : 0 < k) (hs : 1 < s^2) (hd : 1 < d)
    (rs : 2^(2*k) ≤ s^2) (sd : 2^(4*k) ≤ d)
    (rect : r^(2*k) ≤ (s^2)^(4*k+1)) (square : t^(4*k) ≤ d^(9*k+2)) :
    At k (cost (s^2) r c) (pivot d t b)
      (coeff (s^2) c (4*k+1)) (coeffPivot d b (9*k+2)) := by
  refine ⟨fun n hn => kernel (by omega) hs rs (by omega) rect hn,?_⟩
  intro n hn
  exact estimate (by omega) hd sd (by omega) square hn (total_bound d t b (depth d n))

#print axioms dense
#print axioms extra_bound
#print axioms inverse_bound
#print axioms total_bound
#print axioms counted_total
#print axioms paired
end FiveBoundInverse
