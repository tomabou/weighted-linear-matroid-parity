import PortOwnerReleaseFee
import PortChartRecutHeated
import PortDoorStaged
import BoardChronicleCapTariff
import BoardChronicleDoorEnter
import BoardChroniclePorter
import PortEpochSeatCount
/-! Sum of the executed Door-view scans, reconstruction, price movement,
and post-deletion rebinding. No hidden unit is charged as a further ticket:
its own itinerary is bounded by the seats already billed. -/
namespace PortEpoch.Later
open PortBill (physical)
open PortEpoch.Physical
open PortOwnerView.Arm
open PortChart.Exit
open RollKernel (Recipe)
open TensorBlocks (Table)

theorem hotTally {K n : Nat} (a : Recipe .rect (2*K) (4*K+1)) (pos : 0<n)
    (children units ticks seats j : Nat) (seen:units≤seats) :
    DensePair.fee n + 1328*physical n + Door.listFee n children +
      Doorway.bill a.tab n children units ticks +
      ((Door.perSide n+(488*physical n+75))+Door.perSide n) + Door.pulseFee a n j +
      rate n seats + settleCutsFee n + Recut.shrinkFee a.tab n + 100000*physical n ≤
    Door.pulseFee a n j + Door.stripeCost a.tab n 1000000 children ticks seats +
      hotExtras a.tab n := by
  have lo : 64≤physical n := by unfold physical; omega
  have aliasFee:=releaseOwner_bound pos seats
  have dock:=Nat.mul_le_mul_left children (show 19*physical n+23≤20*physical n by omega)
  have cut:=Nat.mul_le_mul_left (physical n) seen
  unfold Door.listFee Reader.Bit.quote Reader.Bit.Awake.gatherFee Doorway.bill
    Door.perSide Door.portage Door.stripeCost hotExtras Recut.shrinkFee
    PortStrips.Recede.collapseFee Recut.heatFee Schur.inspectFee
  rw [Nat.mul_comm children (20*physical n),Nat.mul_assoc] at dock
  rw [Nat.mul_comm children (physical n),Nat.mul_comm seats (physical n)]
  rw [Nat.mul_assoc] at aliasFee
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at dock ⊢
  omega

#print axioms hotTally
end PortEpoch.Later
