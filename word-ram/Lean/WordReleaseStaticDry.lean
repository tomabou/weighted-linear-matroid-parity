import WordCPUColdBody
import WordAuditBindMount
import WordGaugeOutputPlot

/-! No native output in the actual signed initialization or mounted calendar. -/
namespace WordRAM.Native.Flow
open WordAudit.Clock.Bind (mountedAt)
open WordRAM.FieldCPU.Cold (setupCode)
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

theorem Dry.coldSetup (T:TensorBlocks.Table) (p:Nat) : Dry (setupCode T p) := by
  unfold setupCode
  exact Dry.cat (byScan rfl) (Dry.cat (byScan rfl) (Dry.cat (byScan rfl) (Dry.weave _ _)))

theorem Dry.mountedCalendar (T:TensorBlocks.Table) (p:Nat) : Dry (mountedAt T p) := by
  unfold mountedAt WordAudit.Clock.Bind.body WordAudit.Clock.Bind.flags
  exact Dry.calendar T _ _ _ _ _ _ _ _ _ _ _ _

#print axioms Dry.coldSetup
#print axioms Dry.mountedCalendar
end WordRAM.Native.Flow
