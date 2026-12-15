import WordBootScaleTime
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The integer powered inequality used for replay has exactly the
advertised real exponent, with a separate archimedean choice for every
positive epsilon. This only converts verified bounds; it does not supply
any unverified search execution. -/
namespace WordRAM.WordTime

set_option maxHeartbeats 800000

theorem real_bound {k m n C t : Nat} (hk : 0<k) (hn : 1≤n) {ε : ℝ}
    (e : 1/(2*(k:ℝ))≤ε)
    (h : t^(2*k)≤(C*m)^(2*k)*n^(5*k+1)) :
    (t:ℝ)≤(C:ℝ)*m*(n:ℝ)^((5:ℝ)/2+ε) := by
  let y : ℝ := 5/2 + 1/(2*(k:ℝ))
  have ny : 0≤(n:ℝ) := by positivity
  have kp : 0<(k:ℝ) := by exact_mod_cast hk
  have np : 1≤(n:ℝ) := by exact_mod_cast hn
  have ex : y*((2*k:Nat):ℝ)=((5*k+1:Nat):ℝ) := by
    unfold y
    push_cast
    field_simp
  have nPow : (n:ℝ)^(5*k+1:Nat)=((n:ℝ)^y)^(2*k:Nat) := by
    rw [←Real.rpow_mul_natCast ny,ex,Real.rpow_natCast]
  have hp : (t:ℝ)^(2*k:Nat) ≤ ((C:ℝ)*m*(n:ℝ)^y)^(2*k:Nat) := by
    rw [mul_pow,←nPow]
    exact_mod_cast h
  have ep : 0<((2*k:Nat):ℝ) := by push_cast; positivity
  have r : (t:ℝ)≤(C:ℝ)*m*(n:ℝ)^y := by
    apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) ep).mp
    simpa only [Real.rpow_natCast] using hp
  exact le_trans r (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le np (by unfold y; linarith)) (by positivity))

theorem exponent_choice {ε : ℝ} (εp : 0<ε) :
    ∃ k : Nat, 0<k ∧ 1/(2*(k:ℝ))≤ε := by
  obtain ⟨k,h⟩ := exists_nat_gt (max 1 (1/ε))
  have kpos : 0<(k:ℝ) := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) h.le)
  have le : 1/ε≤(k:ℝ) := le_trans (le_max_right _ _) h.le
  have one : 1≤(k:ℝ)*ε := (div_le_iff₀ εp).mp le
  refine ⟨k,by exact_mod_cast kpos,(div_le_iff₀ (by positivity)).mpr ?_⟩
  nlinarith

#print axioms real_bound
#print axioms exponent_choice
end WordRAM.WordTime
