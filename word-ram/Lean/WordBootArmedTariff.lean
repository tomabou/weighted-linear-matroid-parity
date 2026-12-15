import WordBootArmed
import WordBootWarmTariff

namespace WordBootArmedTariff
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordBootWarmTop (bill)
open WordRAM.FieldCPU.Seal (fee)
open WordAudit.Foreign.Weave (cacheCost firstCost pinCost once openingCost budget addressPrice)
open PortController (grand span)
open PortBill (physical)
open WordAudit (blockWidth)

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P] {u : Input F P}

theorem total (legal : u.Legal) (even : u.m%2=0) :
    bill u+fee u.n+1+(5+(span u+1)*49)+cacheCost (physical u.n)+firstCost u ≤
      15100000*(u.m*u.n*u.n*blockWidth (grand u)) := by
  let n := u.n
  let G := grand u
  let w := blockWidth G
  let M := u.m*n*n*w
  have m1 := legal.1
  have mn := legal.2.1
  have n1 : 1≤n := Nat.le_trans m1 mn
  have w1 : 1≤w := by unfold w blockWidth; omega
  have nn : n*n≤M := by
    have h : n*n≤u.m*n*n := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right n (Nat.mul_le_mul_right n m1)
    exact Nat.le_trans h (Nat.le_mul_of_pos_right _ w1)
  have m0 : n≤M := Nat.le_trans (Nat.le_mul_of_pos_right n n1) nn
  have g2 : G≤2*n := by unfold G n grand ParityPriceDigits.count Input.n at *; omega
  have s4 : span u≤4*n := by unfold span n; omega
  have gg : G*G≤4*M := by
    have h := Nat.mul_le_mul g2 g2
    rw [show 2*n*(2*n)=4*(n*n) by ring] at h
    exact Nat.le_trans h (Nat.mul_le_mul_left 4 nn)
  have boot : bill u+fee u.n+1≤12100000*M := WordBootWarmTariff.total legal even
  change bill u+fee u.n+1+(5+(span u+1)*49)+cacheCost (physical u.n)+firstCost u ≤15100000*M
  unfold cacheCost firstCost pinCost once openingCost budget addressPrice physical
  change bill u+fee u.n+1+(5+(span u+1)*49)+(300*(64*n)+300)+
    (568*(64*n)+292+8+(704000*(G*G)+36+25)+1) ≤ _
  omega

#print axioms total
end WordBootArmedTariff
