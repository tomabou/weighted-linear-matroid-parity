import PortOwnerDensePair
import PortOwnerArrivalCold

namespace PortOwnerView.Arm
open PortBill (physical)
open PortEpoch.Physical.Door (perSide portage)

theorem densePair_bound {n : Nat} (pos : 0<n) : DensePair.fee n≤1100*physical n := by
  have h : 64≤physical n := by unfold physical;omega
  unfold DensePair.fee PortGauge.Trim.Yard.Files.Repair.Remove.startFee
    PortGauge.Trim.Yard.Files.Repair.readFee PortGauge.Trim.Yard.Files.Repair.Remove.locateFee
    PortScanMeta.fee PortGauge.Reroll.seekFee
  omega

theorem settleCuts_bound {n : Nat} (pos : 0<n) : settleCutsFee n≤4150*physical n := by
  have h : 64≤physical n := by unfold physical;omega
  unfold settleCutsFee perSide portage
  omega

theorem releaseOwner_bound {n : Nat} (pos : 0<n) (d : Nat) :
    DensePair.fee n+rate n d+settleCutsFee n ≤ 6500*physical n+(106*physical n)*d := by
  have lo : 64≤physical n := by unfold physical;omega
  have a:=densePair_bound pos
  have b:=settleCuts_bound pos
  have c:=Nat.mul_le_mul_right d (by omega : 105*physical n+37≤106*physical n)
  unfold rate Page.bill
  omega

#print axioms releaseOwner_bound
end PortOwnerView.Arm
