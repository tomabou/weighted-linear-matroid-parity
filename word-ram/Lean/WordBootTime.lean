import WordBootWordLength
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Ring

/-! Uniform numerical absorption of all logarithmic factors in the
invoice, without analytic axioms or hiding costs in the machine model.
The hypothesis here is a *bound* on the physical invoices, not a claim
that those invoices are already implemented. -/
namespace WordRAM.WordTime

def factor (d : Nat) := 3*d.factorial*2^d

theorem log_power (d : Nat) {n : Nat} (hn : 1≤n) :
    logUnit n ^ d ≤ factor d * n := by
  let l := (n+2).log2
  have a : 2^l ≤ n+2 := Nat.log2_self_le (by omega)
  have b : 2^l ≤ 3*n := by omega
  calc
    logUnit n^d = (l+1)^d := rfl
    _ ≤ (l+1).ascFactorial d := Nat.pow_succ_le_ascFactorial (l+1) d
    _ = d.factorial*(l+d).choose d := Nat.ascFactorial_eq_factorial_mul_choose l d
    _ ≤ d.factorial * 2^(l+d) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
    _ = (d.factorial*2^d)*2^l := by rw [Nat.pow_add]; ring
    _ ≤ (d.factorial*2^d)*(3*n) := Nat.mul_le_mul_left _ b
    _ = factor d*n := by unfold factor; ring

def extra (d k : Nat) := 4^k*factor (d*(2*k))
def coefficient (C d k : Nat) := C*extra d k

theorem extra_pos (d k : Nat) : 0<extra d k := by
  unfold extra factor
  exact Nat.mul_pos (Nat.pow_pos (by decide))
    (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.factorial_pos _)) (Nat.pow_pos (by decide)))

theorem envelope {C d k m n w t : Nat} (hk : 0<k) (hn : 1≤n)
    (square : w*w≤4*n) (bound : t≤C*m*n*n*w*(logUnit n)^d) :
    t^(2*k) ≤ ((coefficient C d k)*m)^(2*k)*n^(5*k+1) := by
  have a : w^(2*k) ≤ (4*n)^k := by
    rw [Nat.pow_mul,Nat.pow_two]
    exact Nat.pow_le_pow_left square _
  have b : ((logUnit n)^d)^(2*k) ≤ factor (d*(2*k))*n := by
    rw [←Nat.pow_mul]
    exact log_power _ hn
  have g : extra d k≤(extra d k)^(2*k) := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (extra_pos d k) (by omega : 1≤2*k)
  calc
    t^(2*k) ≤ (C*m*n*n*w*(logUnit n)^d)^(2*k) := Nat.pow_le_pow_left bound _
    _ = (C*m)^(2*k)*(n*n)^(2*k)*w^(2*k)*((logUnit n)^d)^(2*k) := by
      simp only [Nat.mul_pow]
      ring
    _ ≤ (C*m)^(2*k)*(n*n)^(2*k)*(4*n)^k*(factor (d*(2*k))*n) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ a) b
    _ = (C*m)^(2*k)*extra d k*n^(5*k+1) := by
      unfold extra
      rw [show 5*k+1=2*k+2*k+k+1 by omega]
      simp only [Nat.mul_pow,Nat.pow_add,Nat.pow_one]
      ring
    _ ≤ (C*m)^(2*k)*(extra d k)^(2*k)*n^(5*k+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ g)
    _ = ((coefficient C d k)*m)^(2*k)*n^(5*k+1) := by
      unfold coefficient
      simp only [Nat.mul_pow]
      ring

theorem target {C d k m n w t : Nat} (hk : 0<k) (hn : 1≤n)
    (square : w*w≤4*n) (bound : t≤C*m*n*n*w*(logUnit n)^d) :
    t^(2*k) ≤ ((coefficient C d k)*m)^(2*k)*n^(5*k+2) :=
  Nat.le_trans (envelope hk hn square bound)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by omega)))

#print axioms target
end WordRAM.WordTime
