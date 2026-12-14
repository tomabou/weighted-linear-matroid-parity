import PortDiscoveryPC
/-! Debit for the real matched-event prefix including capture, directory
seeding, and one physical wake. There is no fabricated second clock. -/
namespace PortDiscoveryFee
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

open PortClockPositive (First effort)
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

open PortClockShift (Silent Ticking Active chosenTime)
open PortZero (pulse)
open PortScanRecovered (labels roster)
open PortWalkPath (Prepared)
open PortScanArena (Arena)
open PortLaunch.Records (ptr base)
open ForestLine.Executable (Frontline Desk)
open PortLaunch (frontline)
variable {δ : Lex P} {i j : Nat}

open PortPriorityWitness (Seen tickZero shiftZero debit)
open PortClockPositive (Contact)
open PortRecordStart (Payload)
open PortZero (moved)
variable {v : Ctrl F P} {wake done : Nat} {e : Nat×Nat}

open PortPriorityDecode (Captured)
open PortClip (capture)
open PortNativePC (codeSite)
variable {reject ret : Nat} {right gap tail : Program}

def extra (n : Nat) := 900*physical n+162
def allowance (prior : PortRosterBootPC.Ready t price D z) :=
  effort prior+(6+extra D.u.n+1)

theorem charge (prior : PortRosterBootPC.Ready t price D z) :
    allowance prior ≤ 43*(physical D.u.n+FiveScan.reads (note prior).shot.task)*packet t D.u.n := by
  let N := physical D.u.n
  let r := FiveScan.reads (note prior).shot.task
  let p := packet t D.u.n
  have many : 64≤N := by unfold N physical;have := D.positive;omega
  have pp : 68≤p := by unfold p packet;omega
  have pre : effort prior≤29*(N+r)*p := PortZeroPrice.charge prior
  have pay := Nat.mul_le_mul_left (14*(N+r)) pp
  change effort prior+(6+(900*N+162)+1)≤43*(N+r)*p
  rw [show 43=29+14 by decide,Nat.add_mul,Nat.add_mul]
  omega

theorem pay (a : Recipe .rect (2*k) (4*k+1))
    (prior : PortRosterBootPC.Ready a.tab price D z) (hc : PortScanTariff.price a.tab 43≤c)
    (deg : Nat) :
    allowance prior ≤ cost (diff (spent D.u.n (log prior)) (spent D.u.n (initialLog D)))
      (tariff a c deg D.u.n) := by
  have hc' : PortScanTariff.price a.tab 43≤total a c := by unfold total;omega
  rw [log,PortOuterDebit.debit]
  apply Nat.le_trans (charge prior)
  apply Nat.le_trans (Nat.le_add_right _ (FiveIndexCost.allowance (note prior).shot.task))
  exact PortScanTariff.pay a.tab D.positive hc' deg (kernel a D.u.n)
    ⟨physical D.u.n+FiveScan.reads (note prior).shot.task,0,0,
      FiveIndexCost.allowance (note prior).shot.task⟩ (Nat.le_refl _)

#print axioms pay
end PortDiscoveryFee
