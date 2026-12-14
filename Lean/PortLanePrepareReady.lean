import PortLaneHeaders
import PortLaneTaggedStep

/-! Readiness of the selected packet follows from the stored affine
directory and saved sender words. No separate successor controller,
node table, or cheaper lookup is supplied at this interface. -/
namespace PortLanePrepareReady
open Lean.Grind PortChart ParityCode PortDeadlineTree PortLaneHeads
open PortLaneLayout (record)
open PortDeadlineModel (HeapLayout)
open PortDeadlineWalk (Job)
open ParityPrice (Lex)
open FiveScanIndex (Tree depth)
set_option linter.unusedSectionVars false

variable {F P A : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {x : Ctrl F P}

theorem ready {l : HeapLayout d} {base border stop alloc : Nat} {r : Route d}
    {rows : Lanes (Lex P) A d} {trees : Route d → Tree Nat Nat}
    {names : Route d → Nat → Nat} {forbid : Route d → Nat} {old : Route d → Option Nat}
    {fee : Route d → Nat → Lex P} {edge : Route d → Nat → A} {foot : Nat → Prop}
    {send : Route d → Nat} {mode row : Route d → Bool} {js : Route d → List Job}
    (b : PortLaneBook.Book l base alloc rows trees names forbid old fee edge foot x)
    (h : PortLaneHeaders.Headers l base border stop alloc send mode row old js x)
    (selected : x.index 101=record base r) (origin : x.index 100=send r)
    (tag : x.index (send r)=forbid r+1)
    (allocTrue : x.index 60=alloc) (room : alloc+4*depth (trees r)≤x.index 87)
    (ctrlMem : 101<alloc) :
    PortLaneTaggedStep.Ready 100 101 base alloc border stop (forbid r) l r
      (names r) (trees r) (js r) (mode r) (row r) x := by
  have lo := (PortLaneLayout.interval base r).1
  have recRoom := h.endLo r
  refine ⟨b.layout,selected,?_,origin.symm ▸ h.sHi r,origin.symm ▸ tag,?_,?_,b.good r,
    allocTrue,room,by decide,by omega,by decide,ctrlMem,h.well,h.before,h.borderHi,
    h.borderLo,?_,?_,?_,?_,?_,h.route r⟩
  · rw [origin,selected,h.source r]
  · rw [selected]; exact h.flags r
  · rw [selected]; exact (b.dir.cursor r).resident
  · rw [selected]; have := h.arena; omega
  · rw [selected]; omega
  · rw [selected]; exact h.leaf r
  · rw [selected]; exact h.path r
  · rw [selected]; exact h.sealPath r

#print axioms ready
end PortLanePrepareReady
