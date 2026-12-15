import WordGlobalWidth
import WordBootWarmBudget

namespace WordRenewRoom
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordSize (maxPrice)
open PortController (grand)
open WordAudit (blockWidth blockDims)

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P] {u : Input F P}

def cap (u : Input F P) (W : Nat) := 32*grand u*maxPrice u W

theorem sufficient (legal : u.Legal) (W : Nat) :
    WordBootWarmBudget.K u.g W≤cap u W ∧
    grand u*(maxPrice u W+maxPrice u W)≤cap u W := by
  have g1 : 1≤grand u := by have l:=legal.1;unfold grand;omega
  have high : 2*(u.g*W)+2≤maxPrice u W := by
    simp only [maxPrice,WordSize.highest,WordSize.Axis.limit]
    omega
  have h : 2*(u.g*W)+2≤grand u*maxPrice u W := by
    have a := Nat.mul_le_mul_right (maxPrice u W) g1
    exact high.trans (by simpa only [Nat.one_mul] using a)
  constructor
  · simpa only [cap,WordBootWarmBudget.K,Nat.mul_assoc] using Nat.mul_le_mul_left 32 h
  · unfold cap
    rw [Nat.mul_add,Nat.mul_assoc]
    omega

theorem room {b K w : Nat} (s : Small b (3*K+2304*w+64)) :
    Linear.RoomFor b 2 1 K w 1 1 ∧ Linear.RoomFor b 3 1 K w 1 1 := by
  have c (z : Nat) (le : z≤64) : Small b z := s.down (by omega)
  have a := nat_fits (c 1 (by decide))
  refine ⟨⟨c _ (by decide),c _ (by decide),a,a,a,s.down (by omega),s.down (by omega),
    c _ (by decide),s.down ?_,⟨s.down ?_,s.down ?_,s.down ?_⟩⟩,
    ⟨c _ (by decide),c _ (by decide),a,a,a,s.down (by omega),s.down (by omega),
    c _ (by decide),s.down ?_,⟨s.down ?_,s.down ?_,s.down ?_⟩⟩⟩
  all_goals try unfold gramMax
  all_goals omega

theorem physical {d W cold : Nat} (legal : u.Legal) (weights : W≤(u.n+2)^d)
    (size : Small cold 5000) :
    let b := WordGlobalWidth.bits cold d u.n
    let w := blockWidth (grand u)
    Linear.RoomFor b 2 1 (cap u W) w 1 1 ∧ Linear.RoomFor b 3 1 (cap u W) w 1 1 := by
  let b := WordGlobalWidth.bits cold d u.n
  let w := blockWidth (grand u)
  let n := u.n+2
  have gn : grand u≤2*u.n := by
    have h := legal.2.1
    unfold grand ParityPriceDigits.count Input.n at *
    omega
  have gp : 1≤grand u := by have h:=legal.1;unfold grand;omega
  have ⟨w1,_,_,sq⟩ := blockDims gp
  have w8 : w≤8*u.n := by
    have leaf : w≤w*w := Nat.le_mul_of_pos_right w w1
    change w*w≤4*grand u at sq
    omega
  have n2 : 4≤n := by unfold n;have h:=legal.2.1;have h2:=legal.1;unfold Input.n at *;omega
  have np : 1≤n := by omega
  have m1 : 3*grand u≤n^3 := by
    have q := Nat.mul_le_mul_right n (show 16≤n*n from Nat.mul_le_mul n2 n2)
    rw [show n^3=n*n*n by ring]
    unfold n at *
    omega
  have a := WordGlobalWidth.cut (cold:=cold) legal weights 4 (by decide)
  have b' := WordGlobalWidth.address (d:=d) (n:=u.n) (j:=4) size (by decide)
  have nk : 3*cap u W≤(32*maxPrice u W)*n^3 := by
    have z := Nat.mul_le_mul_left (32*maxPrice u W) m1
    unfold cap
    convert z using 1
    ring
  have pad : 2304*w+64≤5000*n^3 := by
    have z := Nat.mul_le_mul_right n (show 16≤n*n from Nat.mul_le_mul n2 n2)
    rw [show n^3=n*n*n by ring]
    unfold n at *
    omega
  have hsum : 3*cap u W+2304*w+64 < 2^b := by
    change (32*maxPrice u W)*n^4<2^b at a
    change 5000*n^4<2^b at b'
    have v : n^3*2≤n^4 := by
      rw [Nat.pow_succ]
      exact Nat.mul_le_mul_left _ (by omega)
    have aa := Nat.mul_le_mul_left (32*maxPrice u W) v
    have bb := Nat.mul_le_mul_left 5000 v
    rw [show (32*maxPrice u W)*(n^3*2)=2*((32*maxPrice u W)*n^3) by ring] at aa
    rw [show 5000*(n^3*2)=2*(5000*n^3) by ring] at bb
    omega
  exact room hsum

theorem queryPhysical {d W cold : Nat} (legal : u.Legal) (weights : W≤(u.n+2)^d)
    (size : Small cold 5000) :
    let b := WordGlobalWidth.bits cold d u.n
    let w := blockWidth (grand u)
    Room b 4 1 16 w ∧ Small b (4*cap u W) := by
  let b := WordGlobalWidth.bits cold d u.n
  let w := blockWidth (grand u)
  let n := u.n+2
  have gn : grand u≤2*u.n := by
    have h := legal.2.1
    unfold grand ParityPriceDigits.count Input.n at *
    omega
  have gp : 1≤grand u := by have h:=legal.1;unfold grand;omega
  have ⟨w1,_,_,sq⟩ := blockDims gp
  have w8 : w≤8*u.n := by
    have leaf : w≤w*w := Nat.le_mul_of_pos_right w w1
    change w*w≤4*grand u at sq
    omega
  have n2 : 4≤n := by unfold n;have h:=legal.2.1;have h2:=legal.1;unfold Input.n at *;omega
  have np : 1≤n := by omega
  have m1 : 4*grand u≤n^3 := by
    have q := Nat.mul_le_mul_right n (show 16≤n*n from Nat.mul_le_mul n2 n2)
    rw [show n^3=n*n*n by ring]
    unfold n at *
    omega
  have a := WordGlobalWidth.cut (cold:=cold) legal weights 4 (by decide)
  have b' := WordGlobalWidth.address (d:=d) (n:=u.n) (j:=4) size (by decide)
  have nk : 4*cap u W≤(32*maxPrice u W)*n^3 := by
    have z := Nat.mul_le_mul_left (32*maxPrice u W) m1
    unfold cap
    convert z using 1
    ring
  have pad : 4096*w+64≤5000*n^3 := by
    have z := Nat.mul_le_mul_right n (show 16≤n*n from Nat.mul_le_mul n2 n2)
    rw [show n^3=n*n*n by ring]
    unfold n at *
    omega
  have hsum : 4*cap u W+4096*w+64 < 2^b := by
    change (32*maxPrice u W)*n^4<2^b at a
    change 5000*n^4<2^b at b'
    have v : n^3*2≤n^4 := by
      rw [Nat.pow_succ]
      exact Nat.mul_le_mul_left _ (by omega)
    have aa := Nat.mul_le_mul_left (32*maxPrice u W) v
    have bb := Nat.mul_le_mul_left 5000 v
    rw [show (32*maxPrice u W)*(n^3*2)=2*((32*maxPrice u W)*n^3) by ring] at aa
    rw [show 5000*(n^3*2)=2*(5000*n^3) by ring] at bb
    omega
  have sl : Small b (4*cap u W+4096*w+64) := hsum
  refine ⟨⟨sl.down ?_,sl.down ?_,sl.down ?_⟩,sl.down (by omega)⟩
  all_goals try unfold gramMax
  all_goals omega

#print axioms queryPhysical
#print axioms physical
end WordRenewRoom
