import PortZeroProgram
import PortChartSweepCapZero

/-! The single outer receipt issued by the dispatcher: immediate
contact is a zero-capped clock; on a miss use the uncapped clock.
The cost of the detector is never silently omitted or billed twice. -/
namespace PortZeroBill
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

open PortZeroPC (First effort rest)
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

def note (prior : PortRosterBootPC.Ready t price D z) : Sample F P :=
  {prior.toSorted.sample with
    cap := if (axisDesk t D z).discover=none then none else some 0}

def log (prior : PortRosterBootPC.Ready t price D z) :=
  put (initialLog D) (note prior).shot

theorem strict (away : (axisDesk t D z).discover=none) :
    note prior=prior.toSorted.sample := by
  unfold note
  simp only [away,↓reduceIte]
  rfl

theorem normal (away : (axisDesk t D z).discover=none) :
    log prior=prior.toSorted.log := by
  rw [log,strict away];rfl

theorem immediate (fire : (axisDesk t D z).discover≠none) :
    (note prior).timed D.sc=some 0 := by
  rw [Sample.timed,ForestLine.Executable.Desk.order_eq
    (note prior).sparse (note prior).rows (note prior).cols]
  have cap : (note prior).cap=some 0 := by simp [note,fire]
  rw [cap]
  exact PortChart.Exit.Sweeper.zeroClock (note prior).sparse D.sc

theorem saved (prior : PortRosterBootPC.Ready t price D z) :
    Certified D.u.m D.u.n (log prior) ∧ Extends (initialLog D) (log prior) ∧
      size (log prior)=size (initialLog D)+1 :=
  PortOuterDebit.entry D.u.m D.u.n (PortPivot.phase2 D.u D.d).M (note prior).shot
    (PortLaunch.canonicalAxes D).1

theorem charge (prior : PortRosterBootPC.Ready t price D z) :
    effort prior ≤ (10*(physical D.u.n+FiveScan.reads (note prior).shot.task))*packet t D.u.n := by
  let N := physical D.u.n
  let p := packet t D.u.n
  have many : 64≤N := by unfold N physical;have := D.positive;omega
  have pp : 1≤p := by unfold p packet;omega
  by_cases e : (axisDesk t D z).discover=none
  · rw [strict e]
    simp only [effort,e,↓reduceIte]
    let r := FiveScan.reads (task prior)
    change N*p+3+((8*N+6*(r+1))*p+1)≤10*(N+r)*p
    have le := Nat.mul_le_mul_right p (show N+(8*N+6*(r+1))+4≤10*(N+r) by omega)
    rw [Nat.add_mul,Nat.add_mul] at le
    omega
  simp only [effort,e,↓reduceIte,Nat.add_zero]
  let r := FiveScan.reads (note prior).shot.task
  change N*p+3≤10*(N+r)*p
  have le := Nat.mul_le_mul_right p (show N+3≤10*(N+r) by omega)
  rw [Nat.add_mul] at le
  omega

theorem pay (a : Recipe .rect (2*k) (4*k+1))
    (prior : PortRosterBootPC.Ready a.tab price D z) (hc : PortScanTariff.price a.tab 10≤c)
    (deg : Nat) :
    effort prior ≤ cost (diff (spent D.u.n (log prior)) (spent D.u.n (initialLog D)))
      (tariff a c deg D.u.n) := by
  have hc' : PortScanTariff.price a.tab 10≤total a c := by unfold total;omega
  rw [log,PortOuterDebit.debit]
  apply Nat.le_trans (charge prior)
  apply Nat.le_trans (Nat.le_add_right _ (FiveIndexCost.allowance (note prior).shot.task))
  exact PortScanTariff.pay a.tab D.positive hc' deg (kernel a D.u.n)
    ⟨physical D.u.n+FiveScan.reads (note prior).shot.task,0,0,
      FiveIndexCost.allowance (note prior).shot.task⟩ (Nat.le_refl _)

#print axioms immediate
#print axioms saved
#print axioms pay
end PortZeroBill
