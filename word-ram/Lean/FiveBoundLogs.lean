import FiveBound

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
The logarithms and their products are absorbed over Nat. All constants
are chosen before the input dimension. No Archimedean assumption on the
weights is involved.
-/
namespace FiveBoundLogs
open FiveBound

/-- Bound an integral power by grouping h into blocks of size e+1. -/
theorem absorb (h e : Nat) : (h+1)^e ≤ (e+1)^e * 2^h := by
  have lo := Nat.div_add_mod h (e+1)
  have hi := Nat.mod_lt h (show 0 < e+1 by omega)
  have group : h+1 ≤ (e+1) * (h/(e+1)+1) := by
    rw [Nat.mul_succ]
    omega
  have grow : h/(e+1)+1 ≤ 2^(h/(e+1)) := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have fit := Nat.le_trans (Nat.mul_le_mul_left (h/(e+1)) (Nat.le_succ e))
    (Nat.div_mul_le_self h (e+1))
  apply Nat.le_trans (Nat.pow_le_pow_left group e)
  rw [Nat.mul_pow]
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (Nat.pow_le_pow_left grow e)
  rw [←Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) fit

theorem log_power (n e : Nat) (hn : 0 < n) :
    (n.log2+1)^e ≤ (e+1)^e*n :=
  Nat.le_trans (absorb _ _) (Nat.mul_le_mul_left _ (Nat.log2_self_le (Nat.ne_of_gt hn)))

/-- An explicit constant, also valid for zero degree and zero multiplier. -/
theorem polylog_cost (c d q n : Nat) (hn : 0 < n) :
    (c*(n.log2+1)^d)^q ≤ (c*(d*q+1)^d)^q*n := by
  rw [Nat.mul_pow,Nat.mul_pow c,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (log_power n (d*q) hn)

theorem polylog (c d : Nat) : Subpoly (fun n => c*(n.log2+1)^d) := by
  intro q _
  refine ⟨(c+1)*(d*q+1)^d,Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _)),?_⟩
  intro n hn
  exact Nat.le_trans (polylog_cost c d q n hn)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.le_succ c)) _))

theorem constant (c : Nat) : Subpoly (fun _ => c) := by
  simpa only [Nat.pow_zero,Nat.mul_one] using polylog c 0

variable {L U : Nat → Nat}

theorem dominated (hu : Subpoly U) (h : ∀ n, 0 < n → L n ≤ U n) : Subpoly L := by
  intro q hq
  obtain ⟨A,pos,g⟩ := hu q hq
  exact ⟨A,pos,fun n hn => Nat.le_trans (Nat.pow_le_pow_left (h n hn) q) (g n hn)⟩

/-- Split a fixed exponent allowance between two factors. -/
theorem split {a b C D q n : Nat} (ha : a^(q*2) ≤ C^(q*2)*n)
    (hb : b^(q*2) ≤ D^(q*2)*n) : (a*b)^q ≤ (C*D)^q*n := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [Nat.mul_pow ((C*D)^q),←Nat.pow_mul,←Nat.pow_mul,Nat.mul_pow,Nat.mul_pow C,Nat.pow_two]
  apply Nat.le_trans (Nat.mul_le_mul ha hb)
  exact Nat.le_of_eq (by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm])

theorem product (hl : Subpoly L) (hu : Subpoly U) : Subpoly (fun n => L n * U n) := by
  intro q hq
  obtain ⟨C,hC,ha⟩ := hl (q*2) (by omega)
  obtain ⟨D,hD,hb⟩ := hu (q*2) (by omega)
  exact ⟨C*D,Nat.mul_pos hC hD,fun n hn => split (ha _ hn) (hb _ hn)⟩

theorem maximum (hl : Subpoly L) (hu : Subpoly U) : Subpoly (fun n => max (L n) (U n)) := by
  intro q hq
  obtain ⟨C,hC,ha⟩ := hl q hq
  obtain ⟨D,_,hb⟩ := hu q hq
  refine ⟨max C D,by omega,?_⟩
  intro n hn
  dsimp only
  by_cases h : L n ≤ U n
  · rw [Nat.max_eq_right h]
    exact Nat.le_trans (hb n hn)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_max_right C D) q))
  rw [Nat.max_eq_left (Nat.le_of_not_ge h)]
  exact Nat.le_trans (ha n hn)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_max_left C D) q))

theorem add (hl : Subpoly L) (hu : Subpoly U) : Subpoly (fun n => L n + U n) := by
  apply dominated (product (constant 2) (maximum hl hu))
  intro n _
  omega

theorem power (hl : Subpoly L) (d : Nat) : Subpoly (fun n => (L n)^d) := by
  induction d with
  | zero => simpa only [Nat.pow_zero] using constant 1
  | succ d ih => simpa only [Nat.pow_succ] using product ih hl

/-- One common envelope can be chosen from separate overhead, rectangular,
and square estimates. -/
theorem envelopes {R S V : Nat → Nat}
    (hl : Subpoly L) (hu : Subpoly U) (hv : Subpoly V)
    (rect : ∀ n, 0 < n → R n ≤ n^2 * U n)
    (square : ∀ n, 0 < n → S n ≤ n^2 * width n * V n) :
    Rates (fun n => max 1 (max (L n) (max (U n) (V n)))) R S := by
  refine ⟨fun n hn => by omega,maximum (constant 1) (maximum hl (maximum hu hv)),?_,?_⟩
  · intro n hn
    exact Nat.le_trans (rect n hn) (Nat.mul_le_mul_left _ (by omega))
  intro n hn
  exact Nat.le_trans (square n hn) (Nat.mul_le_mul_left _ (by omega))

#print axioms absorb
#print axioms log_power
#print axioms polylog_cost
#print axioms polylog
#print axioms constant
#print axioms dominated
#print axioms split
#print axioms product
#print axioms maximum
#print axioms add
#print axioms power
#print axioms envelopes
end FiveBoundLogs
