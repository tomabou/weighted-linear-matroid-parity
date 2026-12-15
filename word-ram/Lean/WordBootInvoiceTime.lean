import WordBootRealTime

/-! If the measured native ordinary and field invoices have a complete
accounting, the two ledgers combine without charging field dispatch
again. This is a numerical lemma for the final admissible execution,
not an assertion that such an execution has already been built. -/
namespace WordRAM.WordTime
open Lean.Grind ParityCode
open WordAudit (blockWidth)
open PortController (grand)

structure Paid {F P : Type} (u : Input F P) (k ordinaryCoeff fieldCoeff logDegree spent : Nat) where
  ordinary : Nat
  field : List Nat
  covers : spent≤ordinary+field.sum
  wordBound : ordinary≤ordinaryCoeff*u.m*u.n*u.n*blockWidth (grand u)*(logUnit u.n)^logDegree
  phaseCount : field.length≤u.m
  fieldBound : ∀j∈field,j^(2*k)≤fieldCoeff^(2*k)*u.n^(5*k+1)

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] {u : Input F P}
  {k C D d t : Nat}

theorem Paid.power (h : Paid u k C D d t) (legal : u.Legal) (pos : 0<k) :
    t^(2*k)≤((2*max (coefficient (3*C) d k) D)*u.m)^(2*k)*u.n^(5*k+1) := by
  have o := WordBootScaleTime.bill legal pos h.wordBound
  have f := fees_power pos h.field h.phaseCount h.fieldBound
  exact Nat.le_trans (Nat.pow_le_pow_left h.covers _) (union_power o f)

theorem Paid.time (h : Paid u k C D d t) (legal : u.Legal) (pos : 0<k) {ε : ℝ}
    (ble : 1/(2*(k:ℝ))≤ε) :
    (t:ℝ)≤((2*max (coefficient (3*C) d k) D:Nat):ℝ)*u.m*(u.n:ℝ)^((5:ℝ)/2+ε) :=
  real_bound pos (Nat.le_trans legal.1 legal.2.1) ble (h.power legal pos)

#print axioms Paid.time
end WordRAM.WordTime
