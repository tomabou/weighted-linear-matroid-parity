import WordBootStartupTariff
import WordSalaryBound
import WordFieldSealLight

/-! Native cold-path invoice including initialization of both comparator
banks and the two-word archive. No asymptotic factor is hidden in the
price-loading or archive step. -/
namespace WordBootWarmTariff
open Lean.Grind WordRAM WordRAM.Native ParityCode
open ParityPriceDigits (count)
open PortController (grand)
open WordAudit (blockWidth)
open WordRAM.FieldCPU.Seal (fee)
open WordRAM.Native.Low32.Salary.Opening (charge limit)

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P}

theorem total (legal : u.Legal) (even : u.m%2=0) :
    WordBootLoading.prior u + WordBootBasis.cost u + WordRAM.FieldCPU.Gauss.charge u +
      charge u + fee u.n + 1 ≤ 12100000*(u.m*u.n*u.n*blockWidth (grand u)) := by
  let n := u.n
  let m := u.m
  let G := grand u
  let s := blockWidth G
  have m1 : 1≤m := legal.1
  have n1 : 1≤n := Nat.le_trans m1 legal.2.1
  have mn : u.m≤u.n := legal.2.1
  have G1 : 1≤G := by unfold G grand; omega
  have G2 : G≤2*n := by unfold G n grand count Input.n at *; omega
  have s1 : 1≤s := by unfold s blockWidth; omega
  have mnn : n*n≤m*n*n := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right n (Nat.mul_le_mul_right n m1)
  have mold : n≤m*n*n*s :=
    Nat.le_trans (Nat.le_mul_of_pos_right n n1) (Nat.le_trans mnn (Nat.le_mul_of_pos_right _ s1))
  have gs : G*G*s≤4*(m*n*n*s) := by
    have a := Nat.mul_le_mul G2 G2
    rw [show 2*n*(2*n)=4*(n*n) by ring] at a
    have b := Nat.mul_le_mul_right s (Nat.le_trans a (Nat.mul_le_mul_left 4 mnn))
    simpa only [Nat.mul_assoc] using b
  have warmBound : charge u≤80000*(m*n*n*s) := by
    have h := Nat.le_trans (limit (u:=u) even G1) (Nat.mul_le_mul_left 20000 gs)
    simpa only [←Nat.mul_assoc] using h
  have extra : fee u.n + 1 ≤ 6000*(m*n*n*s) := by
    unfold fee PortBill.physical
    change 90*(64*n)+30+1≤_
    omega
  have z := WordBootStartupTariff.total legal
  change WordBootLoading.prior u + WordBootBasis.cost u + WordRAM.FieldCPU.Gauss.charge u ≤
    12000000*(m*n*n*s) at z
  change WordBootLoading.prior u + WordBootBasis.cost u + WordRAM.FieldCPU.Gauss.charge u +
      charge u + fee u.n + 1 ≤ 12100000*(m*n*n*s)
  omega

#print axioms total
end WordBootWarmTariff
