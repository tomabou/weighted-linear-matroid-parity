import PortScanRecipe
import TensorOfficial

/-! Derive the RAM recipe for every accuracy index from the integral
tensor theorem. The fixed header is supplied by cofinality. -/
namespace PortEpochBandOfficial
open RollKernel (Recipe)
open StencilPort (header)

theorem recipe (k : Nat) (hk : 0<k) :
    ∃ a : Recipe .rect (2*k) (4*k+1), 128≤header a.tab :=
  PortScanRecipe.select 128 (TensorOfficial.integral k hk).1 (by omega) (by omega) (by omega)

#print axioms recipe
end PortEpochBandOfficial
