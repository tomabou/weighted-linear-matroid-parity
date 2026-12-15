import WordBootLinked
import WordBootWordLength

namespace WordBootFit
open Lean.Grind WordRAM WordRAM.Native ParityCode
open WordRAM.FieldCPU (erase)
open WordRAM.FieldCPU.Gauss (charge bridge charge_le)
open TensorBlocks (Table)
open WordBootLinked (addr prog front)

def coeff (T : Table) (ret : Nat) (tail : List Code) :=
  Address.static (erase (prog T ret tail))+bridge T front.length+ret+
  Address.static WordBootLoader.source+12000000

def bits (T : Table) (ret : Nat) (tail : List Code) (d n : Nat) :=
  logWords (coeff T ret tail) (max 3 (d+1)) n

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [Lean.Grind.IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [Lean.Grind.OrderedAdd P] {u : Input F P}

theorem poly (T : Table) (ret : Nat) (tail : List Code) (legal : u.Legal) :
    addr T ret tail u+charge u ≤ coeff T ret tail * (u.n+2)^3 := by
  let n := u.n+2
  have hn : 0<u.n := Nat.lt_of_lt_of_le legal.1 legal.2.1
  have n1 : 1≤n := by unfold n; omega
  have n3 : n≤n^3 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right n1 (by decide : 1≤3)
  have n3one : 1≤n^3 := Nat.le_trans n1 n3
  have m : u.m≤n := Nat.le_trans legal.2.1 (Nat.le_add_right _ _)
  have j : u.n≤n := Nat.le_add_right _ _
  have nm2 : u.m*u.n≤n^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul m j
  have nm : u.m*u.n≤n^3 :=
    Nat.le_trans nm2 (Nat.pow_le_pow_right n1 (by decide : 2≤3))
  have c2 : 32*u.m*u.n≤32*n^3 := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ nm
  have c3 : 59*u.m*u.n≤59*n^3 := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ nm
  have U : u.m + u.n + (6*(u.m/2)+2) ≤ 10*n^3 := by omega
  have c : charge u ≤ 11935744*n^3 := by
    have e : 2914*(u.m*(64*u.n)*(64*u.n))=11935744*(u.m*u.n*u.n) := by
      rw [show (11935744:Nat)=2914*64*64 by rfl]
      ac_rfl
    have l := charge_le u legal.1 legal.2.1
    rw [e] at l
    have p : u.m*u.n*u.n≤n^3 := by
      rw [Nat.pow_succ]
      exact Nat.mul_le_mul nm2 j
    exact Nat.le_trans l (Nat.mul_le_mul_left _ p)
  have width : WordBootStart.width u≤Address.static WordBootLoader.source+10*n^3 := by
    unfold WordBootStart.width Address.initial
    omega
  let a := Address.static (erase (prog T ret tail))
  let r := bridge T front.length
  have addrSmall : addr T ret tail u ≤ a+r+ret+Address.static WordBootLoader.source+1000*n^3 := by
    unfold addr WordBootWinner.budget
    have nle : u.n≤n^3 := Nat.le_trans j n3
    change max (max 400 (max 83 (WordBootStart.width u)+32*u.m*u.n)+59*u.m*u.n)
      (max a (max r (max ret u.n)))≤_
    omega
  have positive (x : Nat) : x≤x*n^3 := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left x n3one
  change addr T ret tail u+charge u ≤ (a+r+ret+Address.static WordBootLoader.source+12000000)*n^3
  rw [Nat.add_mul]
  have y := positive (a+r+ret+Address.static WordBootLoader.source)
  omega

omit [Lean.Grind.Field F] [DecidableEq F] [Lean.Grind.IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [Lean.Grind.OrderedAdd P] in
theorem price_poly (d W : Nat) (wb : W≤(u.n+2)^d) :
    2*(2*(u.g*W)+W+1)≤8*(u.n+2)^(d+1) := by
  have gn : u.g≤u.n+2 := by unfold Input.n; omega
  have product : u.g*W≤(u.n+2)^(d+1) := by
    rw [Nat.pow_succ,Nat.mul_comm ((u.n+2)^d)]
    exact Nat.mul_le_mul gn wb
  have b : W≤(u.n+2)^(d+1) :=
    Nat.le_trans wb (Nat.pow_le_pow_right (by omega) (by omega))
  have one : 1≤(u.n+2)^(d+1) := Nat.one_le_pow _ _ (by omega)
  omega

theorem all (T : Table) (ret : Nat) (tail : List Code) (legal : u.Legal)
    {d W : Nat} (wb : W≤(u.n+2)^d) :
    let b := bits T ret tail d u.n
    Small b (addr T ret tail u+charge u) ∧ Small b 479 ∧ Small b (2*(2*(u.g*W)+W+1)) := by
  let k := coeff T ret tail
  have K : 479≤k := by unfold k coeff; omega
  have one : 1≤(u.n+2)^(max 3 (d+1)) := Nat.one_le_pow _ _ (by omega)
  have p : k≤k*(u.n+2)^(max 3 (d+1)) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left k one
  let b := bits T ret tail d u.n
  have room {z : Nat} (h : z≤k*(u.n+2)^(max 3 (d+1))) :
      Small b z := logWords_room _ _ _ _ h
  have promote' (a j : Nat) (h : a≤k) (j' : j≤max 3 (d+1)) :
      a*(u.n+2)^j≤k*(u.n+2)^(max 3 (d+1)) :=
    Nat.mul_le_mul h (Nat.pow_le_pow_right (by omega) j')
  exact ⟨room (Nat.le_trans (poly T ret tail legal) (promote' k 3 (Nat.le_refl _) (Nat.le_max_left _ _))),
    room (Nat.le_trans K p),room (Nat.le_trans (price_poly d W wb)
      (promote' 8 (d+1) (by omega) (Nat.le_max_right _ _)))⟩

#print axioms all
end WordBootFit
