import PortLaneCanonical
import PortLaneHot

/-! Build the full live lane book from checked individual first heads.
The only data used for the abstract initial tree are the concrete
per-lane head, tail and signed priority. -/
namespace PortLaneBookInit
open Lean.Grind PortChart ParityCode PortDeadlineTree PortLaneHeads
open PortLaneLayout (record)
open PortDeadlineModel (HeapLayout)
open PortDeadlineWalk (Job)
open PortIndexFootprint (Safe)
open FiveScanIndex (Tree Good remaining)
open ParityPrice (Lex)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {F P A : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {x : Ctrl F P}

def rows (base : Nat) (trees : Route d → Tree Nat Nat) (names : Route d → Nat → Nat)
    (forbid : Route d → Nat) (head : Route d → Option Nat)
    (fee : Route d → Nat → Lex P) (edge : Route d → Nat → A) :=
  PortLaneCanonical.make base
    (fun r => PortLaneSeries.model (fee r) (edge r) (head r) (names r) (forbid r) (trees r))

theorem prepare {l : HeapLayout d} {base alloc : Nat}
    {trees : Route d → Tree Nat Nat} {names : Route d → Nat → Nat} {forbid : Route d → Nat}
    {head : Route d → Option Nat} {fee : Route d → Nat → Lex P} {edge : Route d → Nat → A}
    {foot : Nat → Prop} {ids : Route d → Nat → Prop}
    (geometry : PortLaneLayout.Geometry l base x)
    (dir : PortLaneDirectory.Directory l base alloc trees names foot x)
    (reference : PortLaneLiveRows.Model head names forbid trees ids)
    (good : ∀ r, Good (names r) (trees r))
    (cells : ∀ r, PortDeadlineMerge.cell x (l.slot r) =
      (head r).map (fun i => (fee r i,record base r))) :
    PortLaneBook.Book l base alloc (rows base trees names forbid head fee edge) trees names
      forbid head fee edge foot x := by
  refine ⟨geometry,dir,?_,PortLaneCanonical.slot _ _,PortLaneCanonical.column _ _,good⟩
  apply PortLaneCanonical.heads_eq _ _ _ geometry.valid
  intro r
  rw [PortLaneLayout.at_cell,cells]
  cases h : head r with
  | none =>
    simp [PortLaneSeries.model,h,reference.live r h]
  | some z => simp [PortLaneSeries.model,h]

#print axioms prepare
end PortLaneBookInit
