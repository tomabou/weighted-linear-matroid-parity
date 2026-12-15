import PortRankLedger
import StencilEdit

/-!
A single credit-bearing edit in an actual prefix.  The body includes
address resolution (for a raw retirement label), any required rank
vectors, append, the full width check, materialization, link reinstallation,
and a return jump. It consumes only the factor and rebuild coordinates
of the step's true ledger difference. No positive scan credit is used.
-/
namespace PortEditLedger
open Lean.Grind PortPrefix PortBill FiveStoreBudget PortStencilPortal PortRankLedger
open RollCode (Tape pack)
open FiveStore (Store Op initial)
open PhaseMachine (Bill)
open RollKernel (Recipe)
open ParityCode ParityRectRun
open StencilRelink (Buffer Frame)
open StencilEdit (Kind)

variable {F P : Type} [Field F] [DecidableEq F] {s : Store F} {o : Op F}
  {x : Tape F} {n c j k D : Nat} {before after : Book F P} {bill : Bill} {kind : Kind}
  (a : Recipe .rect (2*k) (4*k+1))

def minimum := StencilEdit.factor a.tab+1

omit [Field F] [DecidableEq F] in
theorem pay (hn : 0<n) (hc : minimum a≤c) (deg : Nat)
    (credit : FiveStoreBudget.credit o=1)
    (h : bill.factors=FiveStoreBudget.credit o ∧ bill.rebuilds=j) :
    1+StencilEdit.fee a (physical n) (FiveBound.width n) j ≤
      cost bill (PortFuel.prices n c deg (StencilRepeat.fee a (physical n))) := by
  apply Nat.le_trans _ (cost_part h n _ c deg)
  have h1 : 1≤c := by unfold minimum at hc;omega
  have h2 : 256≤c := by unfold minimum StencilEdit.factor at hc;omega
  have area : 0<physical n*FiveBound.width n :=
    Nat.mul_pos (Nat.mul_pos (by decide : 0<64) hn) (FiveBound.width_pos hn)
  have p := Nat.mul_le_mul_right (physical n*FiveBound.width n) hc
  have u := Nat.mul_le_mul_right (j*StencilRepeat.fee a (physical n)) h1
  have v := Nat.mul_le_mul_right (j*(physical n)^2) h2
  rw [minimum,Nat.add_mul,Nat.one_mul] at p
  rw [Nat.one_mul] at u
  rw [credit,Nat.one_mul,StencilEdit.fee,Nat.mul_add j,Nat.mul_left_comm j 256,Nat.mul_add j,
    Nat.mul_add c,Nat.mul_add c]
  omega

theorem run (n : Nat) (b : Buffer a.tab s (physical n) (FiveBound.width n) D x)
    (h : StencilEdit.Input x (physical n) (FiveBound.width n) kind o) :
    ∃ y z j, tick (FiveBound.width n) s o=some (z,j) ∧
      StencilCode.Runs (StencilEdit.cmd a kind) x y
        (StencilEdit.fee a (physical n) (FiveBound.width n) j) ∧
      Buffer a.tab z (physical n) (FiveBound.width n) D y ∧ Frame a.tab (physical n) D x y := by
  have padded : FiveBound.width n ≤ TensorAVZ.middle .rect (64*n) :=
    FiveBound.width_iff.mpr (Nat.le_trans (by omega) (FiveBound.width_cover (64*n)))
  have room : 64*n≤64*FiveBound.width n*FiveBound.width n := by
    rw [Nat.mul_assoc,←Nat.pow_two]
    exact Nat.mul_le_mul_left _ (FiveBound.width_cover n)
  exact StencilEdit.run a padded room b h

variable [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [Std.IsLinearOrder P]
  [OrderedAdd P]

theorem execute (ret : Nat) (sc : Scalars P) (input : Input F P) (ctrl : Ctrl F P)
    (front back : Program) (hn : 0<input.n) (hc : minimum a≤c) (deg : Nat)
    (step : Added input.n before after s o) (ok : Certified input.m input.n after)
    (mode : Billed input.n before after bill)
    (b : Buffer a.tab s (physical input.n) (FiveBound.width input.n) D x)
    (h : StencilEdit.Input x (physical input.n) (FiveBound.width input.n) kind o) :
    ∃ y z j i,
      tick (FiveBound.width input.n) s o=some (z,j) ∧
      FiveStoreBudget.run (FiveBound.width input.n) (initial after.initial) after.log.edits=
        some (z,after.resets) ∧
      Segment (PortController.step (wrap (StencilEdit.cmd a kind) ret front back) sc input)
        (pack ctrl x (PortStencilNext.addr front)) (pack ctrl y ret) i ∧
      i ≤ cost bill (PortFuel.prices input.n c deg (StencilRepeat.fee a (physical input.n))) ∧
      Buffer a.tab z (physical input.n) (FiveBound.width input.n) D y ∧
      Frame a.tab (physical input.n) D x y := by
  obtain ⟨y,z,j,e,r,b',f⟩ := run a input.n b h
  have cap := pay a hn hc deg h.credit (step.due ok e mode)
  obtain ⟨i,g,cap'⟩ := paid ret sc input ctrl front back r cap
  exact ⟨y,z,j,i,e,by rw [step.resets ok e];exact step.result e,g,cap',b',f⟩

#print axioms pay
#print axioms run
#print axioms execute
end PortEditLedger
