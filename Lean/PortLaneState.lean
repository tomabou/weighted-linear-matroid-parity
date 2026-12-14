import PortLaneRekey
import PortLaneStamp

/-! Mutating a lane's score does not require rebuilding the entire
tournament. Until the repair runs, only its ancestors may be stale. -/
namespace PortLaneState
open Lean.Grind PortChart ParityCode ParityPrice PortDeadlineTree
open PortDeadlineModel (HeapLayout)
open PortDeadlineMerge (cell)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P]

def rekey (q : Nat) (new : Lex P) (v : Entry (Lex P)) : Entry (Lex P) :=
  if v.2=q then (new,q) else v

def Away (p q : Nat) : Prop :=
  q=0 ∨ q=p ∨ (100≤q ∧ q+1≠p ∧ q≠p+1)

theorem rekey_state (l : HeapLayout d) (x y : Ctrl F P) (p : Nat) (lo : 100≤p)
    (unchanged : ∀ i∈l.cells, y.index i=x.index i ∧ Away p (x.index i))
    (keep : ∀ i, i≠p → i≠p+1 → i≠7 → y.value i=x.value i) :
    l.state y=PortLaneRekey.changeEntry (rekey p (PortDeadlineMerge.key y p)) (l.state x) := by
  have w (i : Nat) (hi : i∈l.cells) :
      cell y i=(cell x i).map (rekey p (PortDeadlineMerge.key y p)) := by
    obtain ⟨same,h⟩ := unchanged i hi
    unfold cell
    rw [same]
    obtain z | eq | sep := h
    · simp [z]
    · simp [eq,show p≠0 by omega,rekey]
    · by_cases eq : x.index i=p
      · simp [eq,show p≠0 by omega,rekey]
      · have q99 : 100≤x.index i := sep.1
        have equalKey : PortDeadlineMerge.key y (x.index i)=PortDeadlineMerge.key x (x.index i) := by
          unfold PortDeadlineMerge.key
          rw [keep _ eq sep.2.2 (by omega),keep _ sep.2.1 (by omega) (by omega)]
        simp [show x.index i≠0 by omega,eq,rekey,equalKey]
  induction l with
  | leaf i => simp [HeapLayout.state,PortLaneRekey.changeEntry,w i (by simp [HeapLayout.cells])]
  | fork i a b ia ib =>
    simp only [HeapLayout.state,PortLaneRekey.changeEntry,w i List.mem_cons_self]
    rw [ia (fun j h => unchanged j (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
        (fun j h => w j (List.mem_cons_of_mem _ (List.mem_append_left _ h))),
        ib (fun j h => unchanged j (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
        (fun j h => w j (List.mem_cons_of_mem _ (List.mem_append_right _ h)))]

theorem ready (l : HeapLayout d) (x y : Ctrl F P) (p : Nat) (lo : 100≤p)
    (unchanged : ∀ i∈l.cells, y.index i=x.index i ∧ Away p (x.index i))
    (keep : ∀ i, i≠p → i≠p+1 → i≠7 → y.value i=x.value i)
    (v : Route d) (valid : (l.state x).Valid)
    (unique : ∀ r, r≠v → ∀ k, (l.state x).at r=some k → k.2≠p) :
    (l.state y).Prepared v := by
  rw [rekey_state l x y p lo unchanged keep]
  exact PortLaneRekey.safe _ valid _ _ (fun r h k e => ite_eq_right (unique r h k e))

#print axioms rekey_state
#print axioms ready
end PortLaneState
