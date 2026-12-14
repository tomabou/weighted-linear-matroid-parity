import FiveBoundInverse

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Numerical effect of tensor powering. Only two finite rank inequalities
at the desired precision remain on the kernel side of the arithmetic
argument. The existence and realization of the underlying decompositions
are distinct algebraic and implementation obligations.
-/
namespace FiveBoundRanks
open FiveBound FiveBoundTensor FiveBoundInverse

variable {d s k r v q e : Nat}

theorem enlarge (hd : 1 < d) (hq : 0 < q) (rank : r^q ≤ d^e) :
    1 < d^q ∧ 2^q ≤ d^q ∧ (r^q)^q ≤ (d^q)^e := by
  have big := Nat.pow_le_pow_left (show 2 ≤ d from hd) q
  refine ⟨Nat.lt_of_lt_of_le hd (Nat.le_self_pow (Nat.ne_of_gt hq) _),big,?_⟩
  rw [←Nat.pow_mul d,Nat.mul_comm q e,Nat.pow_mul]
  exact Nat.pow_le_pow_left rank _

/-- A square long dimension for the rectangle leaves its middle
dimension integral through every level of the powered recursion. -/
def rectSide (s k : Nat) := (s^(2*k))^2

def rectCost (s r c k n : Nat) := cost (rectSide s k) (r^(2*k)) c n

def squareCost (d v b k n : Nat) := pivot (d^(4*k)) (v^(4*k)) b n

theorem larger_rect (hk : 0 < k) (hs : 1 < s^2)
    (rect : r^(2*k) ≤ (s^2)^(4*k+1)) :
    1 < rectSide s k ∧ 2^(2*k) ≤ rectSide s k ∧
      (r^(2*k))^(2*k) ≤ rectSide s k ^ (4*k+1) := by
  have z := enlarge hs (by omega) rect
  rw [rectSide,←Nat.pow_mul s,Nat.mul_comm (2*k) 2,Nat.pow_mul s]
  exact z

theorem priced (hk : 0 < k) (hs : 1 < s^2) (hd : 1 < d)
    (rect : r^(2*k) ≤ (s^2)^(4*k+1)) (square : v^(4*k) ≤ d^(9*k+2))
    (c b : Nat) :
    FiveBoundKernels.At k (rectCost s r c k) (squareCost d v b k)
      (coeff (rectSide s k) c (4*k+1)) (coeffPivot (d^(4*k)) b (9*k+2)) := by
  obtain ⟨a,z,f⟩ := larger_rect hk hs rect
  obtain ⟨j,w,g⟩ := enlarge hd (by omega) square
  exact paired (s:=s^(2*k)) hk a j z w f g

/-- Rank-to-time arithmetic for one k, including block padding, the
square triangular inverse, and an arbitrary polynomial in 1+log₂ n.
c and b bound the block overheads after choosing the powered tensors.
z and l are the global multiplier and logarithm degree. -/
theorem target (hk : 0 < k) (hs : 1 < s^2) (hd : 1 < d)
    (rect : r^(2*k) ≤ (s^2)^(4*k+1)) (square : v^(4*k) ≤ d^(9*k+2))
    (c b z l : Nat) :
    ∃ A : Nat, 0 < A ∧ ∀ (m n t : Nat), 0 < n →
      t ≤ z*m*(n.log2+1)^l*phase n (width n) (rectCost s r c k n) (squareCost d v b k n) →
      t^(2*k) ≤ (A*m)^(2*k)*n^(5*k+2) :=
  FiveBoundKernels.precision hk (priced hk hs hd rect square c b) z l

#print axioms enlarge
#print axioms larger_rect
#print axioms priced
#print axioms target
end FiveBoundRanks
