import WordAfterCutRosterDry
import WordLapseSeal
namespace WordAudit.Clock.Agenda.Send.High.Lapse
open WordRAM.Native.Flow
set_option maxRecDepth 15000
set_option maxHeartbeats 1600000
theorem autoDry (p pc:Nat):Dry (autoAt p pc):=byScan rfl

#print axioms autoDry
end WordAudit.Clock.Agenda.Send.High.Lapse
