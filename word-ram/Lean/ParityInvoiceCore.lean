import Std

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-! Prefix doubling for successive whole ties. -/
namespace ParityInvoiceCore
/-- P is the charge through the actual first hit, including all its ties.
An unsuccessful trial spent at most b and proves that P > b, since one tests
the longest prefix of whole ties costing at most b. No control on the
sizes of individual ties, or on the total cost after the first hit. -/
inductive Doubles (P : Nat) : Nat → List Nat → Prop where
  | done {b a} : a ≤ b → Doubles P b [a]
  | miss {b a e tail} : a ≤ b → b < e → e ≤ P → Doubles P (max (2*b) e) tail → Doubles P b (a::tail)

theorem trial_bound {P b : Nat} {ws : List Nat} (h : Doubles P b ws) :
    ws.sum + b ≤ max (2*b) (4*P) := by
  induction h with
  | done h => simp only [List.sum_cons,List.sum_nil]; omega
  | miss ha hp he _ ih => rw [List.sum_cons]; omega

theorem trial_depth {P b : Nat} {ws : List Nat} (h : Doubles P b ws) :
    2^ws.length * b ≤ max (2*b) (4*P) := by
  induction h with
  | done h => simp only [List.length_cons,List.length_nil]; omega
  | @miss b a e ws ha hp he _ ih =>
    rw [List.length_cons,Nat.pow_succ,Nat.mul_assoc]
    have := Nat.mul_le_mul_left (2^ws.length) (Nat.le_max_left (2*b) e)
    omega

structure Run where
  due : Nat
  costs : List Nat
  proof : Doubles due 1 costs

theorem all_trials (rs : List Run) :
    (rs.map (fun r => r.costs.sum)).sum ≤
      rs.length + 4*(rs.map Run.due).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have := trial_bound r.proof
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

#print axioms trial_bound
#print axioms trial_depth
#print axioms all_trials
end ParityInvoiceCore
