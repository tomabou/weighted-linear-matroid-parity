import PortLaneLiveRows
import PortLaneHeaders

/-! View the current logical head at the same address and orientation
used by the physical raw stencil probe. The record index and matrix
lookup are kept separate from the abstract chronology. -/
namespace PortLaneHot
open Lean.Grind PortChart ParityCode PortDeadlineTree PortLaneHeads
open PortLaneLayout (record)
open PortDeadlineModel (HeapLayout)
open PortDeadlineWalk (Job)
open FiveScanIndex (Tree extract)
open ParityPrice (Lex)
set_option linter.unusedSectionVars false

variable {F P A : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {x : Ctrl F P}

theorem headOf {l : HeapLayout d} {base alloc : Nat}
    {rows : Lanes (Lex P) A d} {trees : Route d → Tree Nat Nat}
    {names : Route d → Nat → Nat} {forbid : Route d → Nat} {old : Route d → Option Nat}
    {fee : Route d → Nat → Lex P} {edge : Route d → Nat → A} {foot : Nat → Prop}
    {safe : Route d → Nat → Prop}
    (b : PortLaneBook.Book l base alloc rows trees names forbid old fee edge foot x)
    (sh : PortLaneLiveRows.Model old names forbid trees safe)
    (r : Route d) (w : Lex P × A) (m : (rows.column r).head?=some w) :
    ∃ i, old r=some i ∧ w=(fee r i,edge r i) ∧ safe r i := by
  rw [b.series] at m
  cases h : old r with
  | none =>
    have gone := sh.live r h
    simp [PortLaneSeries.model,h,gone] at m
  | some i =>
    refine ⟨i,rfl,?_,?_⟩
    · simpa [PortLaneSeries.model,h] using m.symm
    · apply sh.ids r i
      simp [PortLaneLiveRows.contents,PortLaneLiveRows.routeList,h]

theorem rawAt {l : HeapLayout d} {base alloc border stop : Nat}
    {sender : Route d → Nat} {direct row : Route d → Bool} {head : Route d → Option Nat}
    {js : Route d → List Job} {r : Route d}
    (h : PortLaneHeaders.Headers l base border stop alloc sender direct row head js x)
    (selected : x.index 83=record base r) {pointer : Nat} (point : head r=some pointer) :
    x.index (x.index 83+3)=pointer ∧ x.index (x.index 83+2)=sender r ∧
      x.index (x.index 83+5)=PortLaneTag.word (direct r) (row r) := by
  rw [selected]
  exact ⟨by simpa [point] using h.output r,h.source r,h.flags r⟩

theorem nextPrice {base sender j : Nat} {bool : Bool} {y : Ctrl F P}
    (left : 16≤sender ∧ sender+1<base) (right : 16≤j ∧ j+1<base)
    (kept : ∀ i, 16≤i → i<base → y.value i=x.value i) :
    PortIndexPacket.deadline y sender j bool=PortIndexPacket.deadline x sender j bool := by
  unfold PortIndexPacket.deadline PortIndexPacket.price
  rw [kept sender left.1 (by omega),kept (sender+1) (by omega) left.2,
      kept j right.1 (by omega),kept (j+1) (by omega) right.2]

#print axioms headOf
#print axioms rawAt
#print axioms nextPrice
end PortLaneHot
