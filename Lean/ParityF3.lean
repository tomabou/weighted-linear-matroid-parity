import Std

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A concrete field for kernel-reduced examples.
The wrapper keeps finite-field division distinct from natural number division
on the type Fin 3. Every nonzero element modulo three is its own inverse.
-/
namespace ParityF3
open Lean.Grind

def F3 := Fin 3

instance : DecidableEq F3 := inferInstanceAs (DecidableEq (Fin 3))
instance : CommRing F3 := inferInstanceAs (CommRing (Fin 3))

def F3.ofNat (n : Nat) : F3 := Fin.ofNat 3 n
def F3.val (x : F3) : Nat := Fin.val x

theorem square_nonzero (x : F3) (h : x ≠ 0) : x*x = 1 := by
  have fact : ∀ z : Fin 3, z ≠ 0 → z*z = 1 := by decide +kernel
  exact fact x h

instance : Field F3 where
  toCommRing := inferInstance
  toInv := ⟨fun a => a⟩
  toDiv := ⟨fun a b => a*b⟩
  zpow := ⟨fun a n => a ^ n.natAbs⟩
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := by decide +kernel
  inv_zero := rfl
  mul_inv_cancel := square_nonzero _
  zpow_zero a := Semiring.pow_zero a
  zpow_succ a n := Semiring.pow_succ a n
  zpow_neg a n := by
    change a ^ (-n).natAbs = a ^ n.natAbs
    rw [Int.natAbs_neg]

theorem examples : (1 : F3) / 2 = 2 ∧ (2 : F3) + 1 = 0 ∧ (2 : F3)⁻¹ = 2 := by
  decide +kernel

#print axioms square_nonzero
#print axioms examples
end ParityF3
