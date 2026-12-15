import WordBootBasis
import WordBootFit

namespace WordBootBasisBudget
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordRAM.FieldCPU (erase)
open WordRAM.FieldCPU.Gauss (ceiling bridge charge charge_le)
open WordBootWithPrices (frontWith)
open WordBootBasis (attach)
open WordRelative.Source (Good boot seed)
open PortController (grand span)
open ParityPriceDigits (count)
open WordAudit (blockWidth)
open TensorBlocks (Table)

set_option maxRecDepth 7000
set_option maxHeartbeats 1600000

def baseCoeff (T : Table) (ret : Nat) (tail : List Code) :=
  WordBootFit.coeff T ret tail + Address.static (erase (WordBootWithPrices.program T attach ret tail)) +
    bridge T (frontWith attach).length + 600

def bits (T : Table) (ret : Nat) (tail : List Code) (d n : Nat) :=
  logWords (baseCoeff T ret tail) (max 3 (d+1)) n

abbrev oldBound (u : Input F P) := WordBootWinner.budget u+59*u.m*u.n
abbrev cap (T : Table) (ret : Nat) (tail : List Code) (u : Input F P) :=
  ceiling T (frontWith attach) tail ret (max (oldBound u) u.n)+charge u

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [Lean.Grind.IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [Lean.Grind.OrderedAdd P] {u : Input F P}

theorem capBound (T : Table) (ret : Nat) (tail : List Code) (legal : u.Legal) :
    cap T ret tail u≤baseCoeff T ret tail*(u.n+2)^3 := by
  let t := WordBootLinked.addr T ret tail u
  let v := (u.n+2)^3
  let a := Address.static (erase (WordBootWithPrices.program T attach ret tail))
  let c := bridge T (frontWith attach).length
  have t0 : oldBound u≤t := Nat.le_max_left _ _
  have t1 : u.n≤t := by unfold t WordBootLinked.addr; omega
  have t2 : ret≤t := by unfold t WordBootLinked.addr; omega
  have e : ceiling T (frontWith attach) tail ret (max (oldBound u) u.n)≤t+a+c := by
    change max (max (oldBound u) u.n) (max a (max c ret))≤_
    omega
  have o := WordBootFit.poly T ret tail legal
  change t+charge u ≤ WordBootFit.coeff T ret tail*v at o
  have af : a≤a*v := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left a (show 1≤v by unfold v; exact Nat.one_le_pow _ _ (by omega))
  have cf : c≤c*v := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left c (show 1≤v by unfold v; exact Nat.one_le_pow _ _ (by omega))
  change ceiling T (frontWith attach) tail ret (max (oldBound u) u.n)+charge u≤
    (WordBootFit.coeff T ret tail+a+c+600)*v
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
  omega

theorem all (T : Table) (ret : Nat) (tail : List Code) (legal : u.Legal) (even : u.m%2=0)
    {d W : Nat} (w : W≤(u.n+2)^d) :
    let b := bits T ret tail d u.n
    Small b (oldBound u) ∧ Small b 566 ∧ Small b ((u.m+1)*span u+2) ∧
    Small b (2*(2*(u.g*W)+W+1)) ∧ Small b (6*grand u) ∧ Small b (2*(u.g*W)+2) ∧
    Small b (cap T ret tail u) := by
  let b := bits T ret tail d u.n
  let k := baseCoeff T ret tail
  let n := u.n+2
  have K : 600≤k := by unfold k baseCoeff; omega
  have nx : 1≤n := by unfold n; omega
  have n3 : n≤n^3 := by simpa only [Nat.pow_one] using Nat.pow_le_pow_right nx (by decide : 1≤3)
  have min : 1≤n^(max 3 (d+1)) := Nat.one_le_pow _ _ nx
  have minor : k≤k*n^(max 3 (d+1)) := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left k min
  have upgrade (a j : Nat) (le : a≤k) (deg : j≤max 3 (d+1)) :
      a*n^j≤k*n^(max 3 (d+1)) := Nat.mul_le_mul le (Nat.pow_le_pow_right nx deg)
  have port {z : Nat} (h : z≤k*n^(max 3 (d+1))) : Small b z := logWords_room _ _ _ _ h
  have all := port (Nat.le_trans (capBound T ret tail legal)
    (upgrade k 3 (Nat.le_refl _) (Nat.le_max_left _ _)))
  have price := port (Nat.le_trans (WordBootFit.price_poly d W w)
    (upgrade 8 (d+1) (by omega) (Nat.le_max_right _ _)))
  have m := legal.2.1
  have G : grand u≤2*n := by unfold n grand count Input.n at *; omega
  have basis : 6*grand u≤12*n^3 := by omega
  have m1 : u.m+1≤n := by unfold n; omega
  have span : span u≤4*n := by unfold n PortController.span; omega
  have panel : (u.m+1)*PortController.span u≤4*n^3 := by
    have bound := Nat.mul_le_mul m1 span
    rw [show n*(4*n)=4*n^2 by ring] at bound
    exact Nat.le_trans bound (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right nx (by decide)))
  have n13 : 1≤n^3 := Nat.le_trans nx n3
  have workspace : (u.m+1)*PortController.span u+2≤6*n^3 := by omega
  exact ⟨all.down (by unfold cap ceiling; omega),port (Nat.le_trans (by omega : 566≤k) minor),
    port (Nat.le_trans workspace (upgrade 6 3 (by omega) (Nat.le_max_left _ _))),
    price,port (Nat.le_trans basis (upgrade 12 3 (by omega) (Nat.le_max_left _ _))),
    price.down (by omega),all⟩

#print axioms all
end WordBootBasisBudget
