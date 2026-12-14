import PortScanSpace

/-! Keep a full N-word continuation band aside. The existing arena's
worst-case literal allocation covers that band with room to spare. -/
namespace PortLaneScratchBound
open Lean.Grind PortBill PortScanSort
open FiveBound (width)
open PortScanGrow (capacity)
set_option maxHeartbeats 1000000

variable {n L Q : Nat}

theorem spare (hn : 0<n) (hl : L≤2*physical n) (hq : Q≤physical n*physical n) :
    513*physical n+L*(8*levels (physical n)+4*levels (physical n))+
      Q*(4*levels (physical n))+4*levels (physical n)≤capacity (physical n) (width n) := by
  let M := physical n
  have m : 0<M := Nat.mul_pos (by decide : 0<64) hn
  have b := FiveBound.width_pos hn
  have d := Nat.le_trans (PortScanLane.height (Nat.le_refl M)) (PortBill.levels hn)
  have s : M≤M*M := Nat.le_mul_of_pos_right _ m
  have t : M*M≤M*(M*width n) := by
    rw [←Nat.mul_assoc];exact Nat.le_mul_of_pos_right _ b
  have v : width n≤M*(M*width n) := by
    rw [←Nat.mul_assoc];exact Nat.le_mul_of_pos_left _ (Nat.mul_pos m m)
  have w : M*width n≤M*(M*width n) := Nat.le_mul_of_pos_left _ m
  change L≤2*M at hl
  change Q≤M*M at hq
  have lanes := Nat.mul_le_mul hl (show 8*levels M+4*levels M≤120*width n by omega)
  have work := Nat.mul_le_mul hq (show 4*levels M≤40*width n by omega)
  rw [Nat.mul_mul_mul_comm,Nat.mul_assoc 2 120] at lanes
  rw [Nat.mul_left_comm (M*M) 40, Nat.mul_assoc M M] at work
  change 513*M+L*(8*levels M+4*levels M)+Q*(4*levels M)+4*levels M≤capacity M _
  rw [capacity,PortScanGrow.factor,Nat.mul_comm (width n) 1024,
    Nat.mul_left_comm M 1024,Nat.mul_left_comm M 1024]
  omega

theorem capacityRoom {R : Nat} (hn : 0<n) (hl : L≤2*physical n) (hq : Q≤physical n*physical n) :
    let N := physical n
    let H := PortScanArena.limit n R
    R+512*N+L*(8*levels N+4*levels N)+Q*(4*levels N)+4*levels N≤H-N ∧
      H-N+2*levels N≤H := by
  dsimp only
  have fit := spare hn hl hq
  have d := Nat.le_trans (PortScanLane.height (Nat.le_refl (physical n))) (PortBill.levels hn)
  have size := FiveBound.width_le hn
  unfold PortScanArena.limit physical at *
  omega

#print axioms capacityRoom
end PortLaneScratchBound
