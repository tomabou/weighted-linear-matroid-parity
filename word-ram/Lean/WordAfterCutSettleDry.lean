import WordAfterCutWireDry
import WordLapseSettle
namespace WordAudit.Clock.Agenda.Send.High.Lapse
open RollKernel (Recipe)
open WordRAM.Native.Flow
open WordRAM.Native.Consult.Track.Flow.Fuse
open WordAudit.Foreign.Weave

theorem settleDry {k:Nat} (a:Recipe .rect (2*k) (4*k+1)) (p pc:Nat):
    Dry (settle a p pc):=by
  unfold settle
  exact (Dry.wireCut _ _ _).cat ((Roster.dry _ _).cat
    ((WordRAM.Native.Pane.AfterCut.Roll.dry _ _).cat ((Dry.wireLift _ _ _).cat (autoDry _ _))))

theorem settleSize {k:Nat} (a:Recipe .rect (2*k) (4*k+1)) (p pc:Nat):
    (settle a p pc).length=Wire.cutLen a+Wire.liftLen a+591:=by
  rw [settleSpan,settleLen,WordRAM.Native.Pane.AfterCut.Roll.staticWidth];omega

#print axioms settleDry
#print axioms settleSize
end WordAudit.Clock.Agenda.Send.High.Lapse
