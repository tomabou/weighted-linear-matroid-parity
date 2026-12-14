import PortSeedPublish

/-! The packed first-head command and its complete tariff, for the
actual prepared four-bank entry, including the zero-lane case. -/
/-! A full literal row-initialization episode: strict price cut followed by the first ordered extraction and update. -/
namespace PortSeedPair
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRecordBank (Trees)
open PortLaunch.Records (base)
open PortScanRecovered (Ready)
open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 1400000

variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : PortRosterBootPC.Ready t price D x}

open PortRecordBank (chosen labels ofLabels)
open PortLaunch.Records (ptr)
open PortRecordRoute (ord)
open FiveScanIndex (Tree items)
open FiveScanFast (axis)
set_option linter.unusedSectionVars false
open PortDeadlineHeap (spine head)
open PortLaneDirectory (Directory)
open PortLaneHeaders (Headers)
open PortLaneLayout (Geometry)
open FiveScanIndex (Good depth)
open PortLaneDirectory (replaceAt)
open PortLaneLayout (record)
open PortSeedThreshold (Edited source root clipped)
open PortIndexPacket (price deadline)
open ParityPrice (Lex)
open FiveScanIndex (extract)
open PortLaneAdvance (Done)
open PortScanSort (levels)
open PortLaneColdLaunch (Init)
open PortScanTariff (packet)

def firstHeads := block launchIndices ;;ₚ loop (.le 105 101) publish

theorem Padded.depthLe (h : Padded prior y trees) : (zone prior).depth≤levels D.N := by
  have cap := h.maxQueue.2
  have pos : 0<D.N := by have := D.positive;unfold Job.N;omega
  have large := (PortScanSort.padded pos).1
  exact Nat.le_of_not_lt fun u =>
    Nat.not_le_of_lt (Nat.lt_of_le_of_lt cap large)
      (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt u))

theorem Padded.firstTariff (h : Padded prior y trees) :
    3+((queue prior).length*(rowFee prior+6+2)+1)≤8*D.N*packet t D.u.n := by
  have n : 0<D.N := by have := D.positive; unfold Job.N;omega
  have a := h.maxQueue
  have c := h.depthLe
  have big := (PortScanSort.padded n).2.2
  have rate : rowFee prior+6+2≤7*packet t D.u.n := by
    unfold rowFee packet
    change levels D.N≤PortDeadlineBudget.height (PortBill.physical D.u.n) at big
    omega
  have v := Nat.mul_le_mul (Nat.le_trans a.1 a.2) rate
  have t₀ := Nat.mul_le_mul_left D.N (show 4≤packet t D.u.n by unfold packet;omega)
  rw [Nat.mul_left_comm] at v
  rw [Nat.mul_assoc 8]
  omega

theorem warmHeads (p : Init (2*D.N) prior y trees) :
    ∃ z,Runs D.sc D.u firstHeads y z (8*D.N*packet t D.u.n) ∧ Full prior trees y z := by
  obtain ⟨z,w,h⟩ := iterate (sc:=D.sc) (u:=D.u) (body:=publish) (d:=.le 105 101)
    (n:=(queue prior).length) (k:=rowFee prior+6) (Hot prior trees y) (launchHot p)
    (fun _ lt _ s => ⟨by rw [test,s.limit,s.pointer];omega,s.publish p lt⟩)
    (fun _ s=>by rw [test,s.limit,s.pointer];omega)
  exact ⟨z,((straight D.sc D.u y launchIndices).seq w).mono p.1.firstTariff,h⟩

#print axioms Padded.depthLe
#print axioms Padded.firstTariff
#print axioms warmHeads

end PortSeedPair
