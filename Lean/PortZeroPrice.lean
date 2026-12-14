import PortZeroBill
import PortClockArrival
/-! One outer receipt covers the first realized immediate decision,
or the whole miss, ordered positive extract, price update, physical
renewal and correctly prioritized postclock discovery. -/
namespace PortZeroPrice
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open TensorBlocks (Table)
open StencilPort (header)
open PortLaneColdLaunch (Init cursor middle)
open RollKernel (Recipe)
open PortRecordBank (Trees)
open PortScanTariff (packet)
open PortController (join step)
open PortTracked (body)
open PortZero (axisDesk Hold Checked)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {price : Cmd}
  {prior : PortRosterBootPC.Ready t price D z} {k : Nat}

open PortClockPositive (First effort rest)
open PortLaunch (initialLog)
open PortPrefix (Book Certified Extends size diff spent)
open PortScanTariff (unit)
open PortBill (cost physical)
open PortOuterDebit (put)
open PortResidual (tariff)
open PortLaneActual (task)
open PortScanRecovered (pool)
open PortDispatchLedger (kernel)
open PortDispatchSteps (total)
open BoardCalendar (Sample)
open ParityPrice (Lex)


open PortZeroBill (note log strict saved normal immediate)
theorem charge (prior : PortRosterBootPC.Ready t price D z) :
    effort prior ≤ (29*(physical D.u.n+FiveScan.reads (note prior).shot.task))*packet t D.u.n := by
  let N := physical D.u.n
  let p := packet t D.u.n
  have many : 64≤N := by unfold N physical;have := D.positive;omega
  have pp : 1≤p := by unfold p packet;omega
  by_cases e : (axisDesk t D z).discover=none
  · rw [strict e]
    simp only [effort,PortClockRelay.effort,e,↓reduceIte]
    let r := FiveScan.reads (task prior)
    change N*p+3+((24*N+6*(r+1))*p+3*N*p+1)≤29*(N+r)*p
    have le := Nat.mul_le_mul_right p (show N+(24*N+6*(r+1))+3*N+4≤29*(N+r) by omega)
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul] at le
    omega
  simp only [effort,PortClockRelay.effort,e,↓reduceIte,Nat.add_zero]
  let r := FiveScan.reads (note prior).shot.task
  change N*p+3≤29*(N+r)*p
  have le := Nat.mul_le_mul_right p (show N+3≤29*(N+r) by omega)
  rw [Nat.add_mul] at le
  omega

theorem pay (a : Recipe .rect (2*k) (4*k+1))
    (prior : PortRosterBootPC.Ready a.tab price D z) (hc : PortScanTariff.price a.tab 29≤c)
    (deg : Nat) :
    effort prior ≤ cost (diff (spent D.u.n (log prior)) (spent D.u.n (initialLog D)))
      (tariff a c deg D.u.n) := by
  have hc' : PortScanTariff.price a.tab 29≤total a c := by unfold total;omega
  rw [log,PortOuterDebit.debit]
  apply Nat.le_trans (charge prior)
  apply Nat.le_trans (Nat.le_add_right _ (FiveIndexCost.allowance (note prior).shot.task))
  exact PortScanTariff.pay a.tab D.positive hc' deg (kernel a D.u.n)
    ⟨physical D.u.n+FiveScan.reads (note prior).shot.task,0,0,
      FiveIndexCost.allowance (note prior).shot.task⟩ (Nat.le_refl _)

#print axioms pay
end PortZeroPrice
