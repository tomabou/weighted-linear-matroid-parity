import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace WordRAM.WordTime

/-- Convert exact powered machine instruction accounting into its usual
real-exponent form. No real arithmetic is performed by the RAM. -/
theorem realOfPower {t X n k : Nat} (hk : 0<k) (hn : 0<n)
    (bill : t^(2*k)≤X^(2*k)*n^(5*k+1)) :
    (t:ℝ) ≤ (X:ℝ)*(n:ℝ)^((5:ℝ)/2+1/(2*(k:ℝ))) := by
  let α : ℝ := 5/2+1/(2*(k:ℝ))
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have eq : α * ((2*k : ℕ):ℝ) = ((5*k+1 : ℕ):ℝ) := by
    push_cast
    dsimp only [α]
    field_simp
  have bill₁ : (t:ℝ)^(2*k) ≤ (X:ℝ)^(2*k)*(n:ℝ)^(5*k+1) := by exact_mod_cast bill
  apply (Real.rpow_le_rpow_iff (by positivity : 0≤(t:ℝ))
    (by positivity : 0≤(X:ℝ)*(n:ℝ)^α)
    (by positivity : 0<((2*k : ℕ):ℝ))).mp
  rw [Real.rpow_natCast,Real.rpow_natCast,mul_pow,←Real.rpow_mul_natCast (by positivity),eq,Real.rpow_natCast]
  exact bill₁

theorem chooseTuning (ε : ℝ) (h : 0<ε) :
    ∃k:Nat,0<k ∧ 1/(2*(k:ℝ))≤ε := by
  obtain ⟨k,hk⟩:=exists_nat_gt (1/ε)
  have h0:0<1/ε:=by positivity
  have hp:0<(k:ℝ):=h0.trans hk
  refine ⟨k,by exact_mod_cast hp,?_⟩
  have q:= (div_lt_iff₀ h).mp hk
  apply (div_le_iff₀ (by positivity : 0<2*(k:ℝ))).mpr
  nlinarith

theorem realEpsilon {t X n k : Nat} {ε:ℝ} (hk:0<k) (hn:0<n)
    (eps:1/(2*(k:ℝ))≤ε) (b:t^(2*k)≤X^(2*k)*n^(5*k+1)) :
    (t:ℝ) ≤ (X:ℝ)*(n:ℝ)^((5:ℝ)/2+ε) := by
  have one : 1≤(n:ℝ):=by exact_mod_cast hn
  exact (realOfPower hk hn b).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one (add_le_add_right eps _))
      (by positivity))

#print axioms realOfPower
#print axioms chooseTuning
#print axioms realEpsilon
end WordRAM.WordTime
