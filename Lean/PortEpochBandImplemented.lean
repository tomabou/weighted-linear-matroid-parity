import PortEpochBandFinal
import BoardChronicleBandHotAt

namespace PortEpochBandImplemented
open Lean.Grind ParityCode ParityMachine ParityRectRun
open RollKernel (Recipe)
open StencilPort (header)
open PortEpoch.Later.Selection (HotAssembly hotCode bandHotAt capBudget targetAssembly)
set_option maxRecDepth 8200

/-- Assemble the one actual signed cap continuation for the recurrence. -/
theorem assembly {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (wide : 128≤header a.tab) :
    HotAssembly a 0 0 wide (hotCode a) := by
  intro F P _ _ _ _ _ _ _ _ _ _ D mid gap tail site start final hot installed
  exact bandHotAt a D wide D.legal (capBudget a) installed

theorem withRecipe (h : ∀ k, 0<k → ∃ a : Recipe .rect (2*k) (4*k+1), 128≤header a.tab) :
    FiveMachine.Goal := by
  apply targetAssembly
  intro k hk
  obtain ⟨a,wide⟩:=h k hk
  exact ⟨a,0,0,wide,hotCode a,assembly a wide⟩

#print axioms withRecipe
end PortEpochBandImplemented
