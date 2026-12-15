import PortBill
/-! A wholesale phase may spend one two-axis tree point update per
certified candidate edit. This arithmetic lemma identifies exactly
what geometric count is needed: a fixed multiple of N² edits. -/
namespace PortDeadlineBudget
open FiveIndexCost (depth)

def height (N : Nat) := (N*N).log2+1

theorem capacity (N : Nat) : N*N<2^(height N) := Nat.lt_log2_self

theorem height_le {N : Nat} (pos : 0<N) : height N≤2*depth N := by
  have A : N<2^(depth N) := by
    have st : N≤2*N := by omega
    have next := Nat.lt_log2_self (n:=2*N)
    have pw : 2^((2*N).log2+1)≤2^(depth N) := by
      apply Nat.pow_le_pow_right (by decide)
      unfold depth
      omega
    exact Nat.lt_of_le_of_lt st (Nat.lt_of_lt_of_le next pw)
  have sq : N*N<2^(2*depth N) := by
    rw [Nat.mul_comm 2,Nat.pow_mul,Nat.pow_two]
    exact Nat.mul_lt_mul_of_lt_of_le A (Nat.le_of_lt A) (by omega)
  have log := (Nat.log2_lt (by exact Nat.mul_ne_zero (by omega) (by omega) :
    N*N≠0)).mpr sq
  unfold height
  omega

theorem update {N q : Nat} (pos : 0<N) : q*(28*height N+4)≤60*q*depth N := by
  have hi := height_le pos
  have dp : 1≤depth N := by unfold depth;omega
  have per : 28*height N+4≤60*depth N := by omega
  have t := Nat.mul_le_mul_left q per
  rwa [←Nat.mul_assoc,Nat.mul_comm q 60] at t

theorem phase {N q C : Nat} (pos : 0<N) (limit : q≤C*N^2) :
    q*(28*height N+4)≤60*C*N^2*depth N := by
  refine Nat.le_trans (update pos) ?_
  rw [Nat.mul_assoc 60 C (N^2)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ limit)

#print axioms height_le
#print axioms phase
end PortDeadlineBudget
