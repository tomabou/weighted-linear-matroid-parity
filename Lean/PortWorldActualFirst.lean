import PortWorldActualWarm
import PortWorldSeries
import PortLaneProofBill

/-! Initial stable scan, including real cold-to-hot assembly, literal
controller relocation and recovery of the exact winning ordered pair. -/
namespace PortWorldActual
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open TensorBlocks (Table)
open StencilPort (header)
open PortWorld (Init)
open PortWorld (zone clone Full rowsAt restTree published series firstHeads)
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
  {prior : PortWorld.Request t price D x}

abbrev task (prior : PortWorld.Request t price D x) := prior.task

theorem value (e : Nat×Nat) (hit : e∈FiveScan.order (task prior)) :
    FiveStore.eval (prior.s) (orient (task prior) e).1 (orient (task prior) e).2
      =FiveScan.lookup (task prior) e := by
  have listed := (FiveScan.listed (task prior)).mp hit
  have row (i : Nat) (b : (task prior).g.pos i=true) : i∈prior.desk.shelf.rows :=
    prior.perm.1.subset (of_decide_eq_true b)
  have col (i : Nat) (e : i∈(task prior).xs) (b : (task prior).g.pos i≠true) :
      i∈prior.desk.shelf.cols := by
    apply prior.perm.2.subset
    exact (List.mem_append.mp (show i∈PortRefresh.rows D.u.n prior.desk ++
      PortRefresh.cols D.u.n prior.desk from e)).resolve_left (fun l=>b (decide_eq_true l))
  have ne := listed.side
  unfold orient FiveScan.lookup
  by_cases l : (task prior).g.pos e.1=true
  · rw [ite_eq_left l,ite_eq_left l]
    exact (prior.matrix _ (row _ l) _ (col _ listed.right (fun r=>ne (l.trans r.symm)))).symm
  rw [ite_eq_right l,ite_eq_right l]
  have r : (task prior).g.pos e.2=true := by
    cases a : (task prior).g.pos e.1 <;> cases z : (task prior).g.pos e.2 <;> first | rfl | exact False.elim (l a) | exact False.elim (ne (a.trans z.symm))
  exact (prior.matrix _ (row _ r) _ (col _ listed.left l)).symm

def contact (t : Table) := firstHeads ;;ₚ PortLaneScanRun.program t 102

#print axioms value
end PortWorldActual


