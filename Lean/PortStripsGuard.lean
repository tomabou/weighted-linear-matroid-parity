import PortWorldActualDeadline
import PortStripsSame
namespace PortStrips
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
open PortLaneProofDeadline (packed)
open PortWorldActual (task value contact warm config bill)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {price : Cmd}
  {prior : PortWorld.Request t price D x}

open PortBill (physical)
theorem shadow {j : Nat} {e : Nat×Nat}
    (h : Init (2*D.N) prior y trees) (wide : 128≤header t)
    (won : (FiveScan.run prior.task).winner=some e) (act : Runs D.sc D.u (contact t) y z j) :
    ∀ i,16≤i → i<(zone prior).R → z.value i=y.value i := by
  obtain ⟨w,hot,p⟩ := PortWorld.warmHeads h
  have expanded := warm true h wide p h.1.toPadded.card
  obtain ⟨v,trace,_,lab⟩ := PortLaneProofDeadline.byProjected (sc:=D.sc)
    (config true h wide) (task prior) (series prior trees y) (PortWorldDeadline.checkedOrder h)
    (fun i m=>value i m) expanded
  have same := sameValue act (hot.seq trace)
  obtain ⟨_,_,_,_,_,_,safe,_⟩ := lab e won
  exact fun i lo hi=>(congrFun same i).trans (safe.val _ lo hi)

#print axioms shadow
end PortStrips
