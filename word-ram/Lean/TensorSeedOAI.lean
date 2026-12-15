import TensorSeed
import OAI.LinearAlgebra.MatrixExponent.Integral.UpperBound
import Mathlib.Algebra.BigOperators.Fin

/-!
Exact division-free integral ranks, obtained from
OAI.LinearAlgebra.MatrixExponent.Integral.witness.
The arbitrarily large block sizes are obtained by scaling the three
*exponents* of that theorem, not by invoking a private power lemma.
-/
namespace TensorSeedOAI
open TensorSeed OAI.LinearAlgebra.MatrixExponent
open OAI.LinearAlgebra.MatrixExponent.Rectangle (U benchmark)
open OAI.LinearAlgebra.MatrixExponent.Integral (Rank witness)

variable {i j k r d b a q e : ℕ}

/-- Zero-extend each table as a scalar-valued function on the natural
indices. This extension is only inspected on valid entries. -/
def read (f : Fin r → Fin i × Fin j → ℤ) (l : Fin r) (x : ℕ × ℕ) : ℤ :=
  if h : x.1 < i ∧ x.2 < j then f l (⟨x.1,h.1⟩,⟨x.2,h.2⟩) else 0

theorem restrict (wi : d ≤ i) (wj : d ≤ j) (wk : b ≤ k)
    (rank : Rank ℤ i j k r) : Nonempty (Wires d b r) := by
  obtain ⟨u,v,w,law⟩ := rank
  refine ⟨⟨read u,read v,read w,?_⟩⟩
  intro x y z xi xk yk yj zi zj
  have hx := And.intro (lt_of_lt_of_le xi wi) (lt_of_lt_of_le xk wk)
  have hy := And.intro (lt_of_lt_of_le yk wk) (lt_of_lt_of_le yj wj)
  have hz := And.intro (lt_of_lt_of_le zi wi) (lt_of_lt_of_le zj wj)
  rw [Fin.sum_ofFn]
  simp only [read,dite_eq_left hx,dite_eq_left hy,dite_eq_left hz]
  rw [law]
  simp only [Fin.mk.injEq]

theorem side_nat (n t : ℕ) : Rectangle.side n (t:ℝ) = n^t := by
  rw [Rectangle.side,Real.rpow_natCast,←Nat.cast_pow,Nat.ceil_natCast]

theorem integer_power {n r Q E : ℕ} (hQ : 0 < Q)
    (low : (r:ℝ) < (n:ℝ) ^ ((E:ℝ)/(Q:ℝ))) : r^Q ≤ n^E := by
  have nq : (Q:ℝ) ≠ 0 := by positivity
  have h : (r:ℝ)^Q ≤ (n:ℝ)^E := by
    calc
      (r:ℝ)^Q ≤ ((n:ℝ)^((E:ℝ)/(Q:ℝ)))^Q :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) low.le _
      _ = (n:ℝ)^E := by
        rw [←Real.rpow_mul_natCast (Nat.cast_nonneg n),div_mul_cancel₀ _ nq,Real.rpow_natCast]
  exact_mod_cast h

theorem seed (hq : 0 < q)
    (gap : ∀ t : ℕ, 0 < t →
      U ((t*a:ℕ):ℝ) ((t*a:ℕ):ℝ) (t:ℝ) * ((q*2:ℕ):ℝ) < ((t*a*(2*e-1):ℕ):ℝ)) :
    Seeds a q e := by
  intro B
  let t := B+1
  have ht : 0 < t := Nat.succ_pos _
  have hq' : 0 < q*2 := by omega
  have bound := (lt_div_iff₀ (Nat.cast_pos.mpr hq' : (0:ℝ) < ↑(q*2 : ℕ))).mpr (gap t ht)
  obtain ⟨n,i,j,k,r,hn,hi,hj,hk,rank,low⟩ :=
    witness (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) bound
  change Rectangle.side n ((t*a:ℕ):ℝ) ≤ i at hi
  change Rectangle.side n ((t*a:ℕ):ℝ) ≤ j at hj
  change Rectangle.side n (t:ℝ) ≤ k at hk
  rw [side_nat,Nat.pow_mul] at hi hj
  rw [side_nat] at hk
  have big : t < n^t := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hn _)
  refine ⟨n^t,r,by omega,by omega,restrict hi hj hk rank,?_⟩
  have bnd := integer_power hq' low
  rw [Nat.pow_mul n (t*a),Nat.pow_mul n t] at bnd
  exact bnd

theorem rect_value {t : ℝ} (ht : 0 < t) : U (t*2) (t*2) t = t*4 := by
  have le : t ≤ min (t*2) (t*2) := le_min (by linarith) (by linarith)
  have eq : (t*2+t*2)*t - t*2*(t*2) = 0 := by ring
  rw [U,ite_eq_left le,benchmark,eq,max_self]
  ring

theorem square_value {t : ℝ} (ht : 0 < t) : U t t t = 9*t/4 := by
  have eq : (t+t)*t-t*t = t^2 := by ring
  rw [U,ite_eq_left (le_min le_rfl le_rfl),benchmark,eq,max_eq_left (sq_nonneg t)]
  field_simp
  ring

theorem rectangle (k : ℕ) (hk : 0 < k) : Seeds 2 (2*k) (4*k+1) := by
  apply seed (by omega)
  intro t ht
  have pos : 0 < (t:ℝ) := by exact_mod_cast ht
  rw [show 2*(4*k+1)-1=8*k+1 by omega]
  push_cast
  rw [rect_value pos]
  linarith only [pos]

theorem square (k : ℕ) (hk : 0 < k) : Seeds 1 (4*k) (9*k+2) := by
  apply seed (by omega)
  intro t ht
  have pos : 0 < (t:ℝ) := by exact_mod_cast ht
  rw [show 2*(9*k+2)-1=18*k+3 by omega,Nat.mul_one]
  push_cast
  rw [square_value pos]
  linarith only [pos]

theorem both (k : ℕ) (hk : 0 < k) : Both k := ⟨rectangle k hk,square k hk⟩

#print axioms restrict
#print axioms side_nat
#print axioms integer_power
#print axioms seed
#print axioms rect_value
#print axioms square_value
#print axioms rectangle
#print axioms square
#print axioms both
end TensorSeedOAI
