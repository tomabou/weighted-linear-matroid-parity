import PortEpochBandDeep
import PortEpochDeepTarget

namespace PortEpoch.Later.Selection
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart (Cmd Job)
open StencilPort (header)
open RollKernel (Recipe)
open PortEpoch.Physical.Fixed (FutureDeep)
set_option maxRecDepth 7500

variable {K reject ret final fuel deg extra quiet fuse : Nat}
  {a : Recipe .rect (2*K) (4*K+1)} {price : Cmd}
  {mid gap tail site start : Program}

/-- Only the genuinely new arms not supplied by the fixed dispatcher.
Each receipt is for this precise loaded RAM body, not an extension picked
after inspecting an input. -/
def BandArms (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd)
    (reject ret : Nat) (mid gap tail site start : Program)
    (final fuel deg extra quiet fuse : Nat) (wide : 128≤header a.tab) : Prop :=
  ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    (D : Job F P),
    BandOpens a D.sc D.u price reject ret mid gap tail start final ∧
    BandQuiet a D.sc D.u price reject ret mid gap tail site final fuel deg extra start quiet wide ∧
    BandBirth a D.sc D.u price reject ret mid gap tail site final fuel deg extra start fuse wide

theorem Placed.bandFuture (link : Placed a price reject ret mid gap tail site final start quiet fuse)
    (wide : 128≤header a.tab)
    (cap : enough a.tab≤PortDispatchSteps.total a fuel)
    (bound : margin a.tab+(StencilPivotBuild.price a.tab+7000)≤extra)
    (arms : BandArms a price reject ret mid gap tail site start final fuel deg extra quiet fuse wide) :
    FutureDeep a price reject ret mid gap tail fuel deg extra site final := by
  intro F P _ _ _ _ _ _ _ _ _ _ D _ _ _ _ _
  obtain ⟨op,clock,birth⟩ := arms F P D
  exact ⟨_,link.bandDeep D.legal wide cap bound op clock birth⟩

#print axioms Placed.bandFuture
end PortEpoch.Later.Selection

