import PortPrimePC

/-! The second panel is built exactly once and charged to the actual
first saved sample (capped or uncapped). A K-packet endpoint operation
may then consume the panel before a further receipt is required. -/
namespace PortPrimeFee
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
open PortBill (physical)
open ParityPrice (Lex)
open PortRole (Primed prime primeRun)
open PortDiscoveryWake (Lit front land motion)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {price : Cmd}
  {prior : PortRosterBootPC.Ready t price D z} {k K i j : Nat} {δ : Lex P}
open PortLaunch (initialLog)
open PortPrefix (Book Certified Extends size diff spent)
open PortBill (cost)
open PortResidual (tariff)
open PortDispatchLedger (kernel)
open PortDispatchSteps (total)
open PortZeroBill (note log saved)
open PortPrimePC (Landed fee rest)

theorem charge (prior : PortRosterBootPC.Ready t price D z) (K : Nat) :
    fee prior K≤(82+K)*(physical D.u.n+FiveScan.reads (note prior).shot.task)*packet t D.u.n := by
  let r := FiveScan.reads (note prior).shot.task
  let p := packet t D.u.n
  let N := D.N
  have many : 64≤N := by unfold N Job.N;have := D.positive;omega
  have pp : 68≤p := by unfold p packet;omega
  have pre : PortDiscoveryFee.allowance prior≤43*(N+r)*p := PortDiscoveryFee.charge prior
  have mid := Nat.mul_le_mul_right p (Nat.mul_le_mul_left (38+K) (Nat.le_add_right N r))
  have small : 1≤(N+r)*p := Nat.mul_pos (by omega) (by omega)
  change PortDiscoveryFee.allowance prior+((38+K)*N*p+1)≤(82+K)*(N+r)*p
  rw [show 82+K=43+(38+K)+1 by omega,Nat.add_mul (43+(38+K)) 1,Nat.one_mul,
    Nat.add_mul _ (N+r),Nat.add_mul 43 (38+K),Nat.add_mul (43*(N+r))]
  omega

theorem pay (a : Recipe .rect (2*k) (4*k+1))
    (prior : PortRosterBootPC.Ready a.tab price D z) (hc : PortScanTariff.price a.tab (82+K)≤c)
    (deg : Nat) :
    fee prior K≤cost (diff (spent D.u.n (log prior)) (spent D.u.n (initialLog D)))
      (tariff a c deg D.u.n) := by
  have hc' : PortScanTariff.price a.tab (82+K)≤total a c := by unfold total;omega
  rw [log,PortOuterDebit.debit]
  apply Nat.le_trans (charge prior K)
  apply Nat.le_trans (Nat.le_add_right _ (FiveIndexCost.allowance (note prior).shot.task))
  exact PortScanTariff.pay a.tab D.positive hc' deg (kernel a D.u.n)
    ⟨physical D.u.n+FiveScan.reads (note prior).shot.task,0,0,
      FiveIndexCost.allowance (note prior).shot.task⟩ (Nat.le_refl _)

#print axioms charge
#print axioms pay

end PortPrimeFee
