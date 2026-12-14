import PortEpochBandImplemented
import PortEpochBandRecipe

namespace WeightedLinearMatroidParity

/-- For every positive accuracy index k, one deterministic arithmetic RAM
program solves every legal input over the original field and ordered
price module, with the original powered time bound. -/
theorem timeBound : FiveMachine.Goal :=
  PortEpochBandImplemented.withRecipe PortEpochBandOfficial.recipe

#print axioms timeBound
end WeightedLinearMatroidParity
