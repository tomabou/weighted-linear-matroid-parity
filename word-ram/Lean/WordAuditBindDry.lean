import WordAuditBindReal
import WordGaugeOutputPlot
import WordLapseBank

namespace WordRAM.Native.Flow
open WordAudit.Anchor.Primer
open WordAudit.Foreign.Exact.Pane
open WordAudit.Foreign.Weave.Decking (primeAt finalAt)
set_option maxRecDepth 13000
set_option maxHeartbeats 2500000

theorem Dry.primer (h pc:Nat):Dry (line h pc):=by
  unfold line primeAt Children.full Children.code WordAudit.Foreign.Exact.Pane.stage finalAt
  try dsimp only
  repeat first | apply Dry.cat | exact Dry.weave .. | exact byScan rfl

theorem Dry.primerStamped (h pc:Nat):
    Dry (WordAudit.Clock.Agenda.Send.High.Lapse.stamp ++ line h (pc+1)):=
  Dry.cat (byScan rfl) (Dry.primer h _)

#print axioms Dry.primer
#print axioms Dry.primerStamped
end WordRAM.Native.Flow
