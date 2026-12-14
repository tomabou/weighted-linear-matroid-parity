import PortRecordSort
import PortScanSort

/-! One physical table population plus extraction is below two
full-width packet budgets. This includes padding and the doubling
rounds of the scalar preloader. -/
namespace PortRecordScale
open PortBill PortScanTariff PortScanSort
open TensorBlocks (Table)

theorem depth (n : Nat) (hn : 0<n) : log n+1≤levels (physical n) := by
  have small := (extent hn).2
  have fit : width n≤physical n := by unfold physical;omega
  exact Nat.succ_le_succ ((Nat.le_log2 (by unfold physical;omega : physical n≠0)).mpr fit)

theorem tariff (t : Table) {n k : Nat} (hn : 0<n) (le : k≤8*n) :
    price n k ≤ 2*physical n*packet t n := by
  have pos : 0<physical n := by unfold physical;omega
  have limit := Nat.le_trans (depth n hn) (padded pos).2.2
  have budget : 28*(log n+1)+20≤packet t n ∧ 68≤packet t n := by unfold packet;omega
  have small := (extent hn).2
  have init := Nat.mul_le_mul_left (physical n) budget.2
  have cap := Nat.mul_le_mul
    (show 2*width n+k≤physical n by unfold physical;omega) budget.1
  have second : (28*(log n+1)+17)*k≤k*(28*(log n+1)+20) := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [Nat.add_mul] at cap
  rw [Nat.mul_assoc 2 (physical n)]
  unfold price
  change 64*width n+36+
    ((40*(width n-1)+19)+((44*width n+1)+(4*(4*width n-1)+1))+
      (2*width n*(28*(log n+1)+20)+1)+((28*(log n+1)+17)*k+3))≤_
  rw [show physical n=64*n from rfl] at init ⊢
  rw [show physical n=64*n from rfl] at cap
  omega

#print axioms depth
#print axioms tariff

end PortRecordScale
