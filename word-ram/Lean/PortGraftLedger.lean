import PortGraftCredit
import StencilShearLoop
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
One full row/column graft, in place, including lookup of the raw labels,
all scalar actions, the WHILE traversal and the return jump. Its guard
comes from certification of the after-transcript, and no assigned number
of touches or resets occurs in the precondition.
-/
namespace PortGraftLedger
open Lean.Grind PortPrefix PortBill PortRankLedger PortGraftCredit FiveStoreBudget
open StencilRelink (Buffer Frame)
open StencilGraft (op)
open StencilShearLoop (Args cmd fee factor)
open PortStencilPortal (wrap)
open RollCode (Tape pack)
open FiveStore (Store initial)
open PhaseMachine (Bill)
open RollKernel (Recipe)
open ParityCode ParityRectRun

variable {F P : Type} [Field F] [DecidableEq F] {s : Store F} {x : Tape F}
  {n m c k D d r : Nat} {before after : Book F P} {bill : Bill} {H : List Nat}
  {col : Bool} (a : Recipe .rect (2*k) (4*k+1))

def minimum := 4*PortEditLedger.minimum a

theorem covers : factor a.tab ≤ minimum a ∧ PortEditLedger.minimum a ≤ minimum a ∧
    513 ≤ minimum a := by
  unfold minimum factor PortEditLedger.minimum StencilEdit.factor StencilEdit.overhead
  omega

theorem pay (hn : 0<n) (hc : minimum a≤c) (h : H.length+2≤bill.scan) (deg R : Nat) :
    1+fee a.tab (FiveBound.width n) H.length ≤ cost bill (PortFuel.prices n c deg R) :=
  money (Nat.le_trans (covers a).1 hc) (by unfold factor;omega) hn h deg R

variable [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [Std.IsLinearOrder P]
  [OrderedAdd P]

theorem execute (ret : Nat) (sc : Scalars P) (input : Input F P) (ctrl : Ctrl F P)
    (front back : Program) (hn : 0<input.n) (hc : minimum a≤c) (deg : Nat)
    (h : Added input.n before after s (op F col d r H)) (ok : Certified input.m input.n after)
    (grows : Extends before after) (mode : Billed input.n before after bill)
    (b : Buffer a.tab s (physical input.n) (FiveBound.width input.n) D x)
    (args : Args x (physical input.n) D d r H) :
    ∃ y z j, tick (FiveBound.width input.n) s (op F col d r H)=some (z,0) ∧
      run (FiveBound.width input.n) (initial after.initial) after.log.edits=some (z,after.resets) ∧
      FiveStore.eval z=after.log.edits.foldl FiveStore.dense after.initial ∧
      Segment (PortController.step (wrap (cmd a.tab col) ret front back) sc input)
        (pack ctrl x (PortStencilNext.addr front)) (pack ctrl y ret) j ∧
      j ≤ cost bill (PortFuel.prices input.n c deg (StencilRepeat.fee a (physical input.n))) ∧
      Buffer a.tab z (physical input.n) (FiveBound.width input.n) D y ∧
      Frame a.tab (physical input.n) D x y := by
  have room : 64*input.n≤64*FiveBound.width input.n*FiveBound.width input.n := by
    rw [Nat.mul_assoc,←Nat.pow_two]
    exact Nat.mul_le_mul_left _ (FiveBound.width_cover input.n)
  obtain ⟨z,go,_,_,eq,dense⟩ := found hn h ok
  obtain ⟨y,t,g,l,f⟩ := StencilShearLoop.run b room args go
  have cap := pay a hn hc (invoiceGraft h grows mode) deg (StencilRepeat.fee a (physical input.n))
  obtain ⟨j,e,w⟩ := PortRankLedger.paid ret sc input ctrl front back g cap
  exact ⟨y,z,j,t,eq,dense,e,w,l,f⟩

#print axioms covers
#print axioms pay
#print axioms execute
end PortGraftLedger
