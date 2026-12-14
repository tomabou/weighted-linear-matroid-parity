import PortScanLane
import PortLaneRawContact
import PortLaneTaggedStep

/-! One selected raw contact and one persistent tagged row renewal,
including all actual loads, zero test, and stable heap repair. -/
namespace PortTaggedScanFee
open Lean.Grind
open TensorBlocks (Table)
open FiveBound (width)
open FiveIndexCost (depth)
open PortScanTariff (packet readFee)
open PortScanLane (issue)
open PortBill (physical)
set_option linter.unusedSectionVars false

def charge (t : Table) (n d h : Nat) :=
  20+(StencilRawRead.cost t (width n)+34)+(80*d+28*h+73)+2

theorem one (t : Table) (hn : 0<n) (hw : W≤physical n) (hd : d≤depth W)
    (hh : h≤PortDeadlineBudget.height W) : charge t n d h≤5*packet t n := by
  have old := PortScanLane.issuePaid t hn hw hd hh
  have extra : 64≤packet t n := by unfold packet;omega
  unfold charge issue PortScanLane.update readFee at *
  omega

theorem pass (t : Table) (hn : 0<n) (hw : W≤physical n) (hd : d≤depth W)
    (hh : h≤PortDeadlineBudget.height W) (q : Nat) :
    q*charge t n d h≤5*q*packet t n := by
  have b := Nat.mul_le_mul_left q (one t hn hw hd hh)
  rw [←Nat.mul_assoc,Nat.mul_comm q 5] at b
  exact b

#print axioms one
#print axioms pass
end PortTaggedScanFee
