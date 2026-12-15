import WordBootFiniteCodec
import WordBootWeightSpec
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring

/-! The source model uses rational proof prices. The physical ROM has
only the integer weights, shape, and fixed-width encoded field entries. -/
namespace WordRAM.Native
open Lean.Grind ParityCode

def rational : Scalars ℚ :=
  ⟨1,fun q=>q/2,by norm_num,fun q=>by ring⟩

def integerInput (m g : Nat) (a : Nat→Nat→F) (w : Nat→Int) : Input F ℚ :=
  ⟨m,g,a,fun i=>(w i:ℚ)⟩

theorem integerWeights (m g : Nat) (a : Nat→Nat→F) (w : Nat→Int) :
    WordBootWeightSpec.weightsOK (integerInput m g a w) rational w := by
  intro i _
  change (w i:ℚ)+(w i:ℚ) = (w i+w i) • (1:ℚ)
  rw [zsmul_eq_mul,Int.cast_add,mul_one]

#print axioms integerWeights
end WordRAM.Native
