import PortRefreshSource

/-! The expanded scratch width is a geometric convenience, not an
enlargement of the physical machine or of its packet accounting. -/
namespace PortRefresh
open FiveBound (width width_iff width_cover)
open PortScanTariff (packet readFee)
open PortBill (physical)
open PortDeadlineBudget (height)
open TensorBlocks (Table)
variable {n : Nat}

theorem growth (n : Nat) : width (8*n) ≤ 3*width n := by
  apply width_iff.mpr
  rw [Nat.mul_pow]
  have := width_cover n
  omega

theorem depth (hn : 0<n) : height (physical (8*n)) ≤ height (physical n)+6 := by
  let p := physical n * physical n
  have pos : 0<p := Nat.mul_pos (by unfold physical;omega) (by unfold physical;omega)
  have eq : physical (8*n)*physical (8*n) = 64*p := by
    rw [show physical (8*n)=8*physical n by unfold physical;omega,Nat.mul_mul_mul_comm]
  have power : 64*p<2^(6+(p.log2+1)) := by
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (by decide)
  have sz := (Nat.log2_lt (show 64*p≠0 by omega)).mpr power
  unfold height
  rw [eq];change (64*p).log2+1≤p.log2+1+6
  omega

theorem triple (t : Table) (hn : 0<n) : packet t (8*n)≤3*packet t n := by
  have := growth n
  have := depth hn
  unfold packet readFee StencilRawRead.cost StencilRead.cost
  omega

theorem tariff (t : Table) (hn : 0<n) :
    604*physical n+123+(12*physical (8*n)*packet t (8*n)+1)≤300*physical n*packet t n := by
  have a := Nat.mul_le_mul_left (physical n) (triple t hn)
  have b := Nat.mul_le_mul_left (physical n) (show 68≤packet t n by unfold packet;omega)
  have h : 64≤physical n := by unfold physical;omega
  rw [show physical (8*n)=8*physical n by unfold physical;omega,Nat.mul_assoc 12,Nat.mul_assoc 8,
    Nat.mul_assoc 300]
  rw [Nat.mul_left_comm] at a
  omega

#print axioms growth
#print axioms depth
#print axioms triple
#print axioms tariff

end PortRefresh
