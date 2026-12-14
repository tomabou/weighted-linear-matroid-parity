import PortLaneBookSelect
import PortLaneTag

/-! All immutable fields required by a subsequent row packet survive
the chosen-lane update. The only changing words are its head and
tail; both are updated to the exact newly extracted pointers. -/
namespace PortLaneHeaders
open Lean.Grind PortChart ParityCode PortDeadlineTree
open PortLaneLayout (record)
open PortDeadlineModel (HeapLayout)
open PortDeadlineWalk (Job Chain)
open FiveScanIndex (Tree extract)
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {x y : Ctrl F P}

structure Headers (l : HeapLayout d) (base border stop alloc : Nat)
    (sender : Route d → Nat) (direct row : Route d → Bool) (head : Route d → Option Nat)
    (js : Route d → List Job) (x : Ctrl F P) : Prop where
  well : l.Valid
  before : ∀ i∈l.cells, 100≤i ∧ i<border
  borderHi : 100≤border
  borderLo : border≤stop
  arena : stop≤base
  endLo : ∀ (r : Route d), record base r+5<alloc
  leaf : ∀ (r : Route d), x.index (record base r)=l.slot r
  path : ∀ (r : Route d), Chain x border (x.index (record base r+1)) (js r)
  sealPath : ∀ (r : Route d), PortDeadlineSort.Sealed border stop (x.index (record base r+1)) (js r)
  route : ∀ (r : Route d), (js r).map PortDeadlineModel.Job.model=l.jobs r
  source : ∀ (r : Route d), x.index (record base r+2)=sender r
  sHi : ∀ (r : Route d), 100≤sender r
  flags : ∀ (r : Route d), x.index (record base r+5)=PortLaneTag.word (direct r) (row r)
  output : ∀ (r : Route d), x.index (record base r+3)=(head r).getD 0

theorem next {l : HeapLayout d} {base border stop alloc k used lane shift : Nat} {r : Route d}
    {sender : Route d → Nat} {mode row : Route d → Bool} {head : Route d → Option Nat}
    {js : Route d → List Job} {t : Tree Nat Nat} {names : Nat → Nat}
    (a : Headers l base border stop alloc sender mode row head js x)
    (chosen : x.index lane=record base r)
    (step : PortLaneAdvance.Done x y l r t names alloc k used lane (mode r)) :
    Headers l base border stop (alloc+shift) sender mode row
      (fun q => if q=r then (extract names k t).1 else head q) js y := by
  have low : 100≤base := by
    have := a.borderHi; have := a.borderLo; have := a.arena; omega
  have side (i : Nat) (m : i∈l.cells) : i<base := by
    have := (a.before i m).2; have := a.borderLo; have := a.arena; omega
  have safe q i (h : i<6) (clean : i≠3 ∧ i≠4) :
    y.index (record base q+i)=x.index (record base q+i) :=
    PortLaneRetain.word step chosen low (a.endLo q) side i h (.inr clean)
  have ph (q : Route d) : y.index (record base q+1)=x.index (record base q+1) := safe q 1 (by decide) (by decide)
  refine ⟨a.well,a.before,a.borderHi,a.borderLo,a.arena,
    (fun q => Nat.lt_of_lt_of_le (a.endLo q) (Nat.le_add_right _ _)),?_,?_,?_,a.route,?_,a.sHi,?_,?_⟩
  · intro q
    exact (by simpa only [Nat.add_zero] using safe q 0 (by decide) (by decide) :
      y.index (record base q)=x.index (record base q)).trans (a.leaf q)
  · intro q
    rw [ph q]
    apply PortDeadlineSort.sealed_transport _ (a.path q) (a.sealPath q)
    intro i hi h
    have ih := a.borderHi
    have left := (PortLaneLayout.interval base r).1
    have endR := a.endLo r
    have lowR := a.arena
    have no : i∉l.cells := fun p => by have :=(a.before _ p).2; omega
    exact (step.lower i (by omega) (by omega) no (by rw [chosen];omega) (by rw [chosen];omega)).symm
  · intro q; rw [ph q]; exact a.sealPath q
  · exact fun q => (safe q 2 (by decide) (by decide)).trans (a.source q)
  · exact fun q => (safe q 5 (by decide) (by decide)).trans (a.flags q)
  · intro q
    by_cases eq : q=r
    · subst q
      simpa [chosen] using step.receiver
    · simp only [ite_eq_right eq]
      exact (PortLaneRetain.word step chosen low (a.endLo q) side 3 (by decide) (.inl eq)).trans (a.output q)

theorem transport {l : HeapLayout d} {base border stop alloc : Nat}
    {sender : Route d → Nat} {mode row : Route d → Bool} {head : Route d → Option Nat}
    {js : Route d → List Job}
    (h : Headers l base border stop alloc sender mode row head js x)
    (index : ∀ i≥border, y.index i=x.index i) :
    Headers l base border stop alloc sender mode row head js y := by
  have lo : base≥border := Nat.le_trans h.borderLo h.arena
  have eq (r : Route d) (i : Nat) : y.index (record base r+i)=x.index (record base r+i) := by
    have h := (PortLaneLayout.interval base r).1
    exact index _ (by omega)
  have leaf (r : Route d) : y.index (record base r)=l.slot r := by
    simpa using (eq r 0).trans (h.leaf r)
  refine ⟨h.well,h.before,h.borderHi,h.borderLo,h.arena,h.endLo,leaf,?_,?_,h.route,
    (fun r => (eq r 2).trans (h.source r)),h.sHi,(fun r => (eq r 5).trans (h.flags r)),
    (fun r => (eq r 3).trans (h.output r))⟩
  · intro r
    rw [eq r 1]
    exact PortDeadlineSort.sealed_transport (fun i hi _ => (index i hi).symm) (h.path r) (h.sealPath r)
  · intro r
    rw [eq r 1]
    exact h.sealPath r

#print axioms transport
#print axioms next
end PortLaneHeaders
