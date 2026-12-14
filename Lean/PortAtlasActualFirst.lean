import PortAtlasActualWarm
import PortAtlasSeries
import PortLaneProofBill

/-! Initial stable scan, including real cold-to-hot assembly, literal
controller relocation and recovery of the exact winning ordered pair. -/
namespace PortAtlasActual
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open TensorBlocks (Table)
open StencilPort (header)
open PortAtlas (Init)
open PortAtlas (zone clone Full rowsAt restTree published series firstHeads)
open PortRecordBank (Trees)
open PortScanSort (levels)
open PortScanTariff (packet)
open RollKernel (Recipe)
open PortLaneProofBill (orient)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {price : Cmd}
  {prior : PortAtlas.Request t price D x}

abbrev task (prior : PortAtlas.Request t price D x) := prior.task

theorem value (e : Nat×Nat) :
    FiveStore.eval (PortScanRecovered.start D) (orient (task prior) e).1 (orient (task prior) e).2
      =FiveScan.lookup (task prior) e := by
  rw [FiveStore.initial_exact]
  have q : (task prior).M=(PortPivot.phase2 D.u D.d).M := by
    exact prior.matrix
  rw [FiveScan.lookup,q]
  unfold orient
  cases (task prior).g.pos e.1 <;> rfl

def contact (t : Table) := firstHeads ;;ₚ PortLaneScanRun.program t 102

#print axioms value
end PortAtlasActual

