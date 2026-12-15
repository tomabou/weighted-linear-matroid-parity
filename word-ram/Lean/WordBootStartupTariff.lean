import WordBootCertified
import WordBootLoading

/-! The fully native prefix tariff is dominated by the same
m*n^2*sqrt(n) envelope as the complete algorithm. -/
namespace WordBootStartupTariff
open Lean.Grind WordRAM WordRAM.Native ParityCode
open WordRAM.FieldCPU.Gauss (charge charge_le)
open WordRAM.Native.Low32.Seed (tariff)
open WordRAM.Native.Low32.Seed.Gate (cost per lim)
open WordRAM.Native.Low32.Seed.Gate.Serial (bounds)
open PortController (grand)
open ParityPriceDigits (count)
open WordAudit (blockWidth)

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P]
  [DecidableLE P] [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P}

omit [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem low (legal : u.Legal) : bounds u + 52 ≤ 6000*(u.n*u.n) := by
  let n := u.n
  let G := grand u
  have m : u.m≤n := legal.2.1
  have npos : 1≤n := Nat.lt_of_lt_of_le legal.1 m
  have g : u.g≤n := by unfold n Input.n; omega
  have c : count u≤n := by unfold count n Input.n at *; omega
  have gs : G≤2*n := by unfold G grand; omega
  have sq : n≤n*n := Nat.le_mul_of_pos_right _ npos
  have pos2 : 1≤n*n := Nat.mul_pos npos npos
  have row : per u≤90*n := by unfold per lim; omega
  have sc : u.m*per u≤90*(n*n) := by
    have e := Nat.mul_le_mul m row
    rwa [show n*(90*n)=90*(n*n) by ring] at e
  have a : 7+200*(G+1)≤607*n := by omega
  have b : 2*G+1≤5*n := by omega
  have z : (7+200*(G+1))*(2*G+1)≤3035*(n*n) := by
    have e := Nat.mul_le_mul a b
    rwa [show 607*n*(5*n)=3035*(n*n) by ring] at e
  change cost u+(67+823*G+tariff G)+52≤6000*(n*n)
  unfold cost tariff lim
  omega

theorem total (legal : u.Legal) :
    WordBootLoading.prior u + WordBootBasis.cost u + charge u ≤
      12000000*(u.m*u.n*u.n*blockWidth (grand u)) := by
  let n := u.n
  let m := u.m
  let G := grand u
  let s := blockWidth G
  have mn : m≤n := legal.2.1
  have mp : 1≤m := legal.1
  have np : 1≤n := Nat.le_trans mp mn
  have sn : 1≤s := by unfold s blockWidth; omega
  have n2 : n≤n*n := Nat.le_mul_of_pos_right _ np
  have mn2 : m*n≤m*n*n := Nat.le_mul_of_pos_right _ np
  have nnm : n*n≤m*n*n := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right n (Nat.mul_le_mul_right n mp)
  have msmall : m≤m*n*n := Nat.le_trans (Nat.le_mul_of_pos_right _ np) mn2
  have np' : n≤m*n*n := Nat.le_trans n2 nnm
  have g : u.g≤n := by unfold n Input.n; omega
  have one : 1≤m*n*n := Nat.mul_pos (Nat.mul_pos mp np) np
  have G2 : G≤2*n := by
    unfold G grand count
    unfold n Input.n at *
    omega
  have prior : WordBootLoading.prior u≤1829*(m*n*n) := by
    unfold WordBootLoading.prior
    change 1743*m*n+32*u.g+16*(m/2)+38≤_
    rw [Nat.mul_assoc]
    omega
  have lo := low legal
  have lo' : bounds u+52 ≤ 6000*(m*n*n) := Nat.le_trans lo (Nat.mul_le_mul_left _ nnm)
  have hi : 1700*(G*G*s)≤6800*(m*n*n*s) := by
    have a := Nat.mul_le_mul G2 G2
    have b : G*G≤4*(m*n*n) :=
      Nat.le_trans a (by rw [show 2*n*(2*n)=4*(n*n) by ring]; exact Nat.mul_le_mul_left _ nnm)
    apply Nat.le_trans (Nat.mul_le_mul_left 1700 (Nat.mul_le_mul_right s b))
    rw [show 1700*(4*(m*n*n)*s)=6800*(m*n*n*s) by ring]
  have ga := charge_le u legal.1 legal.2.1
  have gc : charge u≤11935744*(m*n*n) := by
    have e : 2914*(u.m*(64*u.n)*(64*u.n))=11935744*(m*n*n) := by
      unfold m n
      rw [show (11935744:Nat)=2914*64*64 by rfl]
      ac_rfl
    rwa [e] at ga
  have multiply : m*n*n≤m*n*n*s := Nat.le_mul_of_pos_right _ sn
  change WordBootLoading.prior u+(bounds u+52+1700*(G*G*s))+charge u≤12000000*(m*n*n*s)
  omega

#print axioms total
end WordBootStartupTariff
