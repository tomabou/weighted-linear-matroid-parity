import PortPivotPaid
import PeelProbe

/-!
Charge the measured support-discovery loop, seal, and cursor setup before
a queued exchange. A positive L charges L actual rank additions, not a
hypothetical extra scan budget; L = 0 draws only on a terminal invoice.
The factor absorbs the entire cursor initialization even at L = 1.
-/
namespace PortPeelSalary
open Lean.Grind PortPrefix PortBill PortPivotSeries PortFuel
open PortRankLedger (Billed)
open PortDispatchLedger (kernel)
open StencilPivotQueue (Pairs)
open FiveStore (Store eval)
open FiveBound (width)
open PhaseMachine (Bill)
open RollKernel (Recipe)
open TensorBlocks (Table)

variable {N w L c n k : Nat}

def fee (t : Table) (N w L : Nat) := 200*(L+1)^2*PeelProbe.fee t w+13*N+30
def minimum (t : Table) := 800*StencilPivotBuild.price t+43

theorem square (hn : 0<N) (h : L≤N) : (L+1)^2 ≤ 4*(max 1 L*N) := by
  have l : L+1≤2*max 1 L := by omega
  have r : L+1≤2*N := by omega
  rw [Nat.pow_two]
  apply Nat.le_trans (Nat.mul_le_mul l r)
  rw [Nat.mul_mul_mul_comm]
  exact Nat.le_refl _
  
theorem bounded (t : Table) (hn : 0<N) (hw : 0<w) (h : L≤N) :
    fee t N w L ≤ minimum t*(max 1 L*(N*w)) := by
  have q := StencilPivotBuild.chargedRead t hw
  have unit : N≤max 1 L*(N*w) := Nat.le_trans (Nat.le_mul_of_pos_right _ hw)
    (Nat.le_mul_of_pos_left _ (by omega))
  have bound := Nat.mul_le_mul (Nat.mul_le_mul_left 200 (square hn h))
    (show PeelProbe.fee t w≤StencilPivotBuild.price t*w by unfold PeelProbe.fee;omega)
  have eq : 200*(4*(max 1 L*N))*(StencilPivotBuild.price t*w)=
      800*StencilPivotBuild.price t*(max 1 L*(N*w)) := by
    rw [←Nat.mul_assoc 200 4,show (200:Nat)*4=800 by decide]
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  rw [eq] at bound
  rw [fee,minimum,Nat.add_mul]
  omega

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] {v : Book F P} {s : Store F}
  {xs : Pairs} {bill : Bill}

theorem amount (R : Nat) (good : Legal (physical n) (eval s) xs)
    (mode : Billed n v (book n v s xs) bill)
    (work : xs≠[] ∨ bill=diff (tab n (book n v s xs)) (spent n v)) :
    max 1 xs.length*(physical n*width n) ≤ cost bill (rent n R) := by
  by_cases zero : xs=[]
  · subst xs
    have endBill := work.resolve_left (by simp)
    have scan : (physical n)^2 ≤ bill.scan := by
      rw [endBill,book]
      simp only [diff,tab,spent,invoice,visits]
      omega
    have pay := Nat.mul_le_mul_right (width n) (Nat.le_trans
      (Nat.le_self_pow (by decide : 2≠0) (physical n)) scan)
    simp only [List.length_nil,show max (1:Nat) 0=1 by decide,Nat.one_mul,cost,Bill.price,rent]
    omega
  have pos := List.length_pos_iff.mpr zero
  have d := (PortPivotFee.due good mode).1
  rw [Nat.max_eq_right pos,←d]
  simp only [cost,Bill.price,rent]
  omega

theorem paid (a : Recipe .rect (2*k) (4*k+1)) (deg : Nat) (hn : 0<n) (hc : minimum a.tab≤c)
    (h : xs.length≤physical n) (good : Legal (physical n) (eval s) xs)
    (mode : Billed n v (book n v s xs) bill)
    (work : xs≠[] ∨ bill=diff (tab n (book n v s xs)) (spent n v)) :
    fee a.tab (physical n) (width n) xs.length ≤ cost bill (prices n c deg (kernel a n)) := by
  rw [PortFuel.scale]
  have high : minimum a.tab≤PortAdaptive.factor c deg n :=
    Nat.le_trans hc (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  exact Nat.le_trans (bounded a.tab (Nat.mul_pos (by decide : 0<64) hn)
    (FiveBound.width_pos hn) h) (Nat.mul_le_mul high (amount _ good mode work))

#print axioms bounded
#print axioms amount
#print axioms paid
end PortPeelSalary
