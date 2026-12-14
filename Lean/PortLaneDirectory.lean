import PortLaneRetain

/-! Resident continuations for every lane in the exact next machine
state. Unaffected rows keep their old tail; the selected row takes the
physically rebuilt tail. Metadata is read at affine, disjoint slots. -/
namespace PortLaneDirectory
open Lean.Grind PortChart ParityCode PortDeadlineTree
open PortLaneLayout (record)
open PortDeadlineModel (HeapLayout)
open PortIndexFootprint (Safe)
open FiveScanIndex (Tree extract depth)
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {x y : Ctrl F P}

structure Directory (l : HeapLayout d) (base bound : Nat)
    (tree : Route d → Tree Nat Nat) (names : Route d → Nat → Nat)
    (foot : Nat → Prop) (x : Ctrl F P) : Prop where
  start : 100≤base
  heapBefore : ∀ i∈l.cells, i<base
  recordBefore : ∀ (q : Route d), record base q+5<bound
  cursor : ∀ q, Safe foot bound (names q) x.index (tree q) (x.index (record base q+4))
  clean : ∀ i, foot i → i∉l.cells ∧ ∀ (q : Route d), i≠record base q+3 ∧ i≠record base q+4

def replaceAt (tree : Route d → Tree Nat Nat) (q : Route d) (t : Tree Nat Nat)
    (r : Route d) := if r=q then t else tree r

theorem next {l : HeapLayout d} {base start k sender lane shift : Nat} {r : Route d}
    {trees : Route d → Tree Nat Nat} {names : Route d → Nat → Nat} {foot : Nat → Prop} {mode : Bool}
    (bank : Directory l base start trees names foot x)
    (xAddr : x.index lane=record base r)
    (step : PortLaneAdvance.Done x y l r (trees r) (names r) start k sender lane mode)
    (new : Safe foot (start+shift) (names r) y.index
      (extract (names r) k (trees r)).2 (y.index (x.index lane+4))) :
    Directory l base (start+shift) (replaceAt trees r (extract (names r) k (trees r)).2) names foot y := by
  refine ⟨bank.start,bank.heapBefore,(fun q => Nat.lt_of_lt_of_le (bank.recordBefore q) (Nat.le_add_right _ _)),
    ?_,bank.clean⟩
  intro q
  by_cases hit : q=r
  · subst q
    rw [xAddr] at new
    simpa [replaceAt] using new
  · simp only [replaceAt,ite_eq_right hit]
    exact PortLaneRetain.cursor step xAddr bank.start (bank.recordBefore q) bank.heapBefore hit (bank.cursor q)
      (fun i h => ⟨(bank.clean i h).1, (bank.clean i h).2 r⟩)

#print axioms next
end PortLaneDirectory
