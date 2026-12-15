import PortPivotLoop
import PortPivotSteps
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
The terminal cursor test is real work. A nonempty list can debit it
to the first actual rank factor. For an empty list one must instead
use the final-stage reservation, or pay the cursor test outside the
ledger. No terminal cost disappears by appealing to an empty fold.
-/
namespace PortPivotFee
open Lean.Grind PortPrefix PortBill PortPivotSeries PortPivotLoop
open PortPivotLocal (execution times)
open PortPivotBook (result held)
open PortPivotGate (charge)
open PortRankLedger (Billed)
open StencilPivotQueue (Pairs)
open FiveStore (Store eval)
open FiveBound (width)
open PhaseMachine (Bill)
open RollKernel (Recipe)
open TensorBlocks (Table)

variable {F P : Type} [Field F] [DecidableEq F] {s : Store F} {v : Book F P}
  {n N w d r c k : Nat} {xs : Pairs} {bill : Bill}
  (a : Recipe .rect (2*k) (4*k+1))

def base (t : Table) := StencilPivotBuild.factor t + StencilEdit.factor t + 64
def minimum (t : Table) := base t+26
def reset (n : Nat) := (physical n)^2 + PortDispatchLedger.kernel a n
def volume (n : Nat) (s : Store F) (xs : Pairs) :=
  xs.length*(physical n*width n)+turns n s xs*reset a n

theorem terminal (hn : 0<N) (hw : 0<w) : charge N ≤ 26*(N*w) := by
  have := Nat.le_mul_of_pos_right N hw
  unfold PortPivotGate.charge StencilPivotFetch.fee
  omega

theorem one (hn : 0<n) (nz : eval s d r≠0) :
    charge (physical n)+execution a n s d r ≤
      base a.tab*(physical n*width n+times n s d r*reset a n) := by
  have pos := Nat.mul_pos (by decide : 0<64) hn
  have w := FiveBound.width_pos hn
  have area : 0<physical n*width n := Nat.mul_pos pos w
  have fee := terminal (N:=physical n) pos w
  have large : 256≤base a.tab := by unfold base StencilEdit.factor;omega
  have cut := Nat.mul_le_mul_left (times n s d r)
    (show StencilRepeat.fee a (physical n)+256*(physical n)^2≤base a.tab*reset a n by
      apply Nat.le_trans _ (Nat.mul_le_mul_right _ large)
      unfold reset PortDispatchLedger.kernel;omega)
  rw [Nat.mul_left_comm (times _ _ _ _) (base a.tab)] at cut
  rw [execution,if_neg nz,StencilEdit.fee,Nat.mul_add (base a.tab)]
  have rate : base a.tab*(physical n*width n) =
      StencilPivotBuild.factor a.tab*(physical n*width n)+
        StencilEdit.factor a.tab*(physical n*width n)+64*(physical n*width n) := by
    rw [base,Nat.add_mul,Nat.add_mul]
  rw [rate]
  omega

theorem all (hn : 0<n) (good : Legal N (eval s) xs) :
    duration a n s xs ≤ base a.tab * volume a n s xs := by
  induction xs generalizing s with
  | nil => simp [duration,volume,turns]
  | cons x xs ih =>
    obtain ⟨d,r⟩ := x
    have e := PortPivotBook.pivot n good.2.2.1
    have legal : Legal N (eval (result n s d r)) xs := by rw [e];exact good.2.2.2
    have v := Nat.add_le_add (one a hn good.2.2.1) (ih legal)
    rw [duration]
    apply Nat.le_trans v
    rw [←Nat.mul_add]
    apply Nat.mul_le_mul_left
    unfold volume
    rw [List.length_cons,Nat.succ_mul,turns,Nat.add_mul]
    omega

variable [IntModule P] [LE P] [DecidableLE P] [Std.IsLinearOrder P] [OrderedAdd P]

theorem due (good : Legal N (eval s) xs) (mode : Billed n v (book n v s xs) bill) :
    bill.factors=xs.length ∧ bill.rebuilds=turns n s xs := by
  have len := (PortPivotSeries.length (eval s) xs).2.2
  rcases mode with h|h <;> rw [h,ledger _ _ good] <;>
    simp [diff,spent,tab,invoice,FiveStoreBudget.adds] at len ⊢ <;> omega

theorem pay (hn : 0<n) (hc : minimum a.tab≤c) (deg : Nat)
    (good : Legal N (eval s) xs) (mode : Billed n v (book n v s xs) bill)
    (work : xs≠[] ∨ bill=diff (tab n (book n v s xs)) (spent n v)) :
    duration a n s xs+charge (physical n) ≤
      cost bill (PortFuel.prices n c deg (PortDispatchLedger.kernel a n)) := by
  have pos : 0<physical n := Nat.mul_pos (by decide : 0<64) hn
  have w := FiveBound.width_pos hn
  obtain ⟨f,r⟩ := due good mode
  have vol : volume a n s xs≤cost bill (rent n (PortDispatchLedger.kernel a n)) := by
    simp only [volume,reset,cost,rent,Bill.price,f,r]
    omega
  have extra : physical n*width n≤cost bill (rent n (PortDispatchLedger.kernel a n)) := by
    by_cases empty : xs=[]
    · subst xs
      have endBill := work.resolve_left (by simp)
      have scan : (physical n)^2 ≤ bill.scan := by
        rw [endBill,book]
        simp only [diff,tab,spent,invoice,visits]
        omega
      have pay := Nat.mul_le_mul_right (width n) (Nat.le_trans
        (Nat.le_self_pow (by decide : 2≠0) (physical n)) scan)
      simp only [cost,Bill.price,rent]
      omega
    have more := Nat.le_mul_of_pos_left (physical n*width n) (List.length_pos_iff.mpr empty)
    exact Nat.le_trans more (Nat.le_trans (Nat.le_add_right _ _) vol)
  rw [PortFuel.scale]
  have high : minimum a.tab≤PortAdaptive.factor c deg n :=
    Nat.le_trans hc (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ high)
  rw [minimum,Nat.add_mul]
  exact Nat.add_le_add (Nat.le_trans (all a hn good) (Nat.mul_le_mul_left _ vol))
    (Nat.le_trans (terminal pos w) (Nat.mul_le_mul_left _ extra))

#print axioms terminal
#print axioms one
#print axioms all
#print axioms due
#print axioms pay
end PortPivotFee
