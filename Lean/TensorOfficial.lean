import TensorSeedOAI
import TensorSeedBundle

/-!
No external rank hypothesis in this file: the imported integral-rank
theorem is used through TensorSeedOAI.  The arithmetic program has a
different instruction list for different shapes and address layouts.
-/
namespace TensorOfficial
open TensorSeedCast TensorSeedBundle

theorem integral (k : Nat) (hk : 0 < k) :
    Exact .rect (2*k) (4*k+1) ∧ Exact .square (4*k) (9*k+2) :=
  ⟨rectangle (TensorSeedOAI.rectangle k hk),square (TensorSeedOAI.square k hk)⟩

theorem rank (k : Nat) (hk : 0 < k) : TensorAVZ.External k :=
  external (TensorSeedOAI.both k hk)

theorem kernels (k : Nat) (hk : 0 < k) :
    ∃ a : TensorAVZ.Kernels k, a.rect.other = [] ∧ a.rect.default.tab.L = 1 ∧
      a.square.other = [] ∧ a.square.default.tab.L = 1 :=
  TensorSeedBundle.pair hk (TensorSeedOAI.both k hk)

theorem multiplication (k : Nat) (hk : 0 < k) :
    Subroutine (2*k) (4*k+1) FiveBound.width ∧ Subroutine (4*k) (9*k+2) id :=
  subroutines hk (TensorSeedOAI.both k hk)

#print axioms integral
#print axioms rank
#print axioms kernels
#print axioms multiplication
end TensorOfficial
