import FiveBill
import FiveRounds

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Charge the very same graft list as the structural search proof, and
the same sequence of external and internal scan tasks as the adaptive
client. No aggregate bound on the search count or on misses is a field.
-/
namespace FiveSchedule
open Lean.Grind FiveAdaptive FiveBill FiveStoreBudget FiveRounds FiveRoundsWork

variable {F Q O : Type} {n : Nat}

def batch : FiveStore.Op F → Option Batch
  | .row d r H => some ⟨true,r,d,H⟩
  | .col d r H => some ⟨false,r,d,H⟩
  | _ => none

theorem footprint (es : List (FiveStore.Op F)) :
    touches es = (FiveRoundsWork.cells (es.filterMap batch)).length := by
  induction es with
  | nil => rfl
  | cons o es ih =>
    rw [List.filterMap_cons]
    cases o <;> simp [touches,FiveBill.cells,batch,FiveRoundsWork.cells] at * <;> omega

theorem flatten (xs : List (Search F Q)) :
    (FiveRoundsWork.cells (xs.flatMap Search.jobs)).length = grafts xs := by
  induction xs with
  | nil => rfl
  | cons s xs ih => simp [FiveRoundsWork.cells,grafts] at *; omega

variable [Field F] [DecidableEq F] [IntModule Q] [LE Q] [DecidableLE Q] [DecidableEq Q] [LT Q]

structure Schedule (n : Nat) (l : Log F Q O) where
  searches : List (Search F Q)
  period : Period (16*n) searches
  layout : FiveStoreLayout.Separate FiveStoreLayout.empty l.edits
  same : l.edits.filterMap batch = searches.flatMap Search.jobs
  ranks : adds l.edits ≤ 32*(16*n + arity searches)
  rebuilds : forced l.edits ≤ 8
  extract : l.queries.length ≤ probes searches + (adds l.edits + 16*n)*(16*n)
  calls : l.outer.length + l.inner.length ≤ searches.length
  outside : List (FiveScanOuter.Snapshot Nat Nat Q F)
  outerEq : l.outer = outside.map FiveScanOuter.Snapshot.task
  externalAxis : ∀ a ∈ outside, a.task.xs.Nodup ∧ a.task.xs ⊆ List.range (16*n)
  exterior : FiveScanOuter.Chain FiveScanOuter.Step outside
  inside : List (FiveScanInner.Snapshot Nat Nat Q F)
  innerEq : l.inner = inside.map FiveScanInner.Snapshot.task
  internalAxis : ∀ a ∈ inside, a.task.xs.Nodup ∧ a.task.xs ⊆ List.range (16*n)
  interior : FiveScanOuter.Chain FiveScanInner.Step inside

variable [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]

theorem count {l : Log F Q O} (h : Schedule n l) : Volume n l := by
  obtain ⟨s,_,a,p,g⟩ := FiveRounds.total h.period
  refine ⟨Nat.le_trans h.extract (Nat.add_le_add_right p _),?_,?_,h.rebuilds,
    Nat.le_trans h.calls s,?_,?_,h.layout⟩
  · rw [footprint,h.same,flatten]
    exact g
  · exact Nat.le_trans h.ranks (Nat.mul_le_mul_left _ (Nat.add_le_add_left a _))
  · rw [h.outerEq]
    exact FiveScanOuter.trace h.externalAxis h.exterior
  · rw [h.innerEq]
    exact FiveScanInner.trace h.internalAxis h.interior

open FiveBound

theorem limit (hn : 0 < n) (A : FiveStore.Mat F) (p : Plan F Q O)
    (h : Schedule n (model A p)) (piv : FiveStoreLayout.Pivots A (model A p).edits)
    (R S : Nat) :
    ∃ t k, play (width n) (FiveStore.initial A) p = some ((model A p).value,t,k) ∧
      FiveStore.eval t = (model A p).edits.foldl FiveStore.dense A ∧
      FiveStore.width t < width n ∧
      fee n (width n) R S k (model A p) ≤ 900000 * phase n (width n) R S :=
  bounded hn A p (count h) piv R S

#print axioms footprint
#print axioms flatten
#print axioms count
#print axioms limit
end FiveSchedule
