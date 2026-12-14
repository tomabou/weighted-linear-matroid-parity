import PortLaneTail
import PortIndexSafePacket

/-! Exact logical row represented by one cached head and one persistent
index tail. Pop exposes either the next chronological candidate or
definitively exhausts the lane; its residual sequence is not guessed. -/
namespace PortLaneSeries
open Lean.Grind
open FiveScanIndex (Tree Good extract remaining)
open PortDeadlineTree (Entry)
set_option linter.unusedSectionVars false

variable {K A : Type}

def model (amount : Nat → K) (toEdge : Nat → A) (old : Option Nat)
    (f : Nat → Nat) (forbid : Nat) (t : Tree Nat Nat) :
    List (K × A) :=
  (old.toList ++ remaining f forbid t).map fun j => (amount j,toEdge j)

theorem popModel (amount : Nat → K) (toEdge : Nat → A) (old : Nat)
    (f : Nat → Nat) (forbid : Nat) (t : Tree Nat Nat) (good : Good f t) :
    (model amount toEdge (some old) f forbid t).tail=
      model amount toEdge (extract f forbid t).1 f forbid (extract f forbid t).2 := by
  unfold model
  simp only [Option.toList_some,List.cons_append,List.nil_append,List.map_cons,List.tail_cons]
  have h := FiveScanIndex.popped f forbid good
  rw [h.2.1,h.2.2.1]
  have e : (remaining f forbid t).head?.toList ++ (remaining f forbid t).tail = remaining f forbid t := by
    cases remaining f forbid t <;> rfl
  rw [e]

theorem nextHead (amount : Nat → K) (toEdge : Nat → A) (f : Nat → Nat)
    (forbid : Nat) (t : Tree Nat Nat) (good : Good f t) :
    ((remaining f forbid t).map (fun j => (amount j,toEdge j))).head? =
      (extract f forbid t).1.map (fun j => (amount j,toEdge j)) := by
  rw [List.head?_map,(FiveScanIndex.popped f forbid good).2.1]

theorem exhausted {t : Tree Nat Nat} {f : Nat → Nat} (forbid : Nat)
    (good : Good f t) (empty : (extract f forbid t).1=none) :
    remaining f forbid (extract f forbid t).2=[] := by
  have p := FiveScanIndex.popped f forbid good
  have q : (remaining f forbid t).head?=none := p.2.1.symm.trans empty
  cases h : remaining f forbid t with
  | nil => simpa [h] using p.2.2.1
  | cons j js => simp [h] at q

#print axioms exhausted
#print axioms popModel
#print axioms nextHead
end PortLaneSeries
