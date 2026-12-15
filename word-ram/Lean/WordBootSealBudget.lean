import WordBootSealLink
import WordBootWarmBudget

/-! The fixed seal suffix uses the very same logarithmic word-size
function. Its extra instructions are bounded inside the polynomial
margin reserved for prices and addresses. -/
namespace WordBootSealBudget
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordRAM.FieldCPU.Seal (fee)
open WordBootSealLink (cap tail)
open WordBootFullWarm (pc0)
open TensorBlocks (Table)

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P] {u : Input F P}

theorem room (T : Table) (back : List Code) (d : Nat) (legal : u.Legal) :
    Small (WordBootWarmBudget.bits T (tail T back) d u.n) (cap T back u+55+fee u.n) := by
  let s := tail T back
  let A := WordBootBasisBudget.baseCoeff T (pc0 T) (WordBootWarmBudget.tailBasis T s)
  let n := u.n+2
  let e := max 3 (d+1)
  let N := n^e
  have pos : 1≤n := by unfold n; omega
  have grow : n^3≤N := Nat.pow_le_pow_right pos (Nat.le_max_left _ _)
  have n_le : n≤N := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right pos (show 1≤e from by unfold e;omega)
  have capN : cap T back u≤A*N :=
    Nat.le_trans (WordBootBasisBudget.capBound T (pc0 T) (WordBootWarmBudget.tailBasis T s) legal)
      (Nat.mul_le_mul_left A grow)
  have slack : 55+fee u.n≤2000000*N := by unfold fee PortBill.physical; unfold n at n_le; omega
  have le : cap T back u+55+fee u.n≤(A+2000000)*N := by rw [Nat.add_mul]; omega
  apply logWords_room
  apply Nat.le_trans le
  apply Nat.mul_le_mul_right
  unfold WordBootWarmBudget.coeff A s
  omega

#print axioms room
end WordBootSealBudget
