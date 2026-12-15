import WordAfterCutDry
import WordGrowRosterFinal
namespace WordAudit.Foreign.Weave.Roster
open WordRAM.Native.Flow
set_option maxRecDepth 14000
set_option maxHeartbeats 1600000

theorem dry (T:TensorBlocks.Table) (pc:Nat):Dry (rosterMaxAt T pc):=by
  unfold rosterMaxAt rosterAt anchor
  exact (((Dry.weave _ _).cat (byScan rfl)).cat
    (Dry.cat (byScan rfl) ((Dry.weave _ _).cat (byScan rfl)))).cat (Dry.weave _ _)

#print axioms dry
end WordAudit.Foreign.Weave.Roster
