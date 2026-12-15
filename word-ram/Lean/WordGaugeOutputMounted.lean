import WordSpotLast
import WordGaugeOutputWindow

namespace WordRAM.Native.Flow
open Ordinary ParityCode ParityRectRun WordRAM.FieldCPU RollKernel
open WordAudit.Clock.Agenda
set_option maxRecDepth 14000
set_option maxHeartbeats 2200000
variable {k:Nat}

theorem Dry.invoke (a:Recipe .rect (2*k) (4*k+1)) (lane:Bool) (p q:Nat):
    Dry (Send.invoke a lane p q):=by
  unfold Send.invoke
  refine Dry.cat (Dry.cat (Dry.cat (Dry.cat ?_ (Dry.place _ _ _)) ?_) ?_) ?_
  · refine Dry.cat (Dry.cat (Dry.cat (Dry.cat (Dry.cat (Dry.cat (Dry.cat (Dry.cat (Dry.cat (Dry.cat (Dry.cat (Dry.place _ _ _) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;> exact byScan rfl
  all_goals exact byScan rfl

theorem Dry.marshal (T:TensorBlocks.Table) (p:Nat):Dry (Send.marshal T p):=byScan rfl

theorem Dry.mounted (a:Recipe .rect (2*k) (4*k+1)) (pc meet rise:Nat):
    Dry (Send.mounted a pc meet rise):=by
  unfold Send.mounted Send.driver
  refine Dry.cat ?_ (Dry.cat ?_ (Dry.cat ?_ (Dry.cat (Dry.marshal _ _)
    (Dry.cat (Dry.invoke _ _ _ _) (Dry.invoke _ _ _ _))))) <;> exact byScan rfl

#print axioms Dry.mounted
end WordRAM.Native.Flow
