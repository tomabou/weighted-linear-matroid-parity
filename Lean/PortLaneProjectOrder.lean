import PortLaneOrder

/-! Forgetting the physical lane ID keeps stable order. Empty padding
rows appended to the tournament do not affect the reference stream. -/
namespace PortLaneProjectOrder
open Lean.Grind PortDeadlineTree PortLaneHeads
open PortLaneOrder (mergeRows ordered columns compare)
set_option linter.unusedSectionVars false
set_option linter.listVariables false

variable {A B : Type}

theorem map_mergeRows {a : A→A→Bool} {b : B→B→Bool} (f : A→B) (xs : List (List A))
    (same : ∀ p ∈ xs.flatten, ∀ q ∈ xs.flatten, a p q=b (f p) (f q)) :
    (mergeRows a xs).map f=mergeRows b (xs.map (List.map f)) := by
  have member (ys : List (List A)) (p : A) : p∈mergeRows a ys ↔ p∈ys.flatten := by
    induction ys with
    | nil => simp [mergeRows]
    | cons z zs ih =>
      rw [mergeRows,List.flatten_cons,(List.merge_perm_append a).mem_iff,List.mem_append,List.mem_append,ih]
  induction xs with
  | nil => rfl
  | cons l ls ih =>
    rw [mergeRows,List.map_cons,mergeRows]
    rw [List.map_merge (fun p hp q hq => same p (by simp [hp]) q (by simp [(member ls q).mp hq])),ih]
    exact fun p lp q lq => same p (by simp [lp]) q (by simp [lq])

theorem empty (cmp : A→A→Bool) (xs : List (List A)) (n : Nat) :
    mergeRows cmp (xs++List.replicate n [])=mergeRows cmp xs := by
  have emptyRows : mergeRows cmp (List.replicate n [])=[] := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,mergeRows,ih]
  induction xs with
  | nil => exact emptyRows
  | cons a as ih => simp [mergeRows,ih]

variable {K S : Type} [LE K] [DecidableLE K] [Std.IsLinearOrder K]

theorem reference (rows : Lanes K A d) (deadline : A→K)
    (referenceState : List S) (rest : S→List A) (next : S→Option (A×S)) (h n : Nat)
    (law : FiveScanTree.Cursor next rest)
    (count : referenceState.length≤2^h)
    (fees : ∀ v∈(columns rows).flatten, v.1.1=deadline v.2)
    (rowsMatch : (columns rows).map (List.map Prod.snd)=
      (referenceState.map rest)++List.replicate n []) :
    (ordered rows).map Prod.snd=
      FiveScanTree.model (fun i j => decide (deadline i≤deadline j)) rest
        (FiveScanTree.build (fun i j => decide (deadline i≤deadline j)) next h referenceState) := by
  rw [PortLaneOrder.ordered_eq]
  have glue : (mergeRows PortLaneOrder.compare (columns rows)).map Prod.snd=
      mergeRows (fun i j => decide (deadline i≤deadline j)) ((columns rows).map (List.map Prod.snd)) :=
    map_mergeRows _ _ (fun p hp q hq => by simp [PortLaneOrder.compare,fees p hp,fees q hq])
  rw [glue,rowsMatch,empty]
  symm
  apply PortLaneOrder.built _ _ _ _ _ law _ _ count
  · intro a b c t s
    simp only [decide_eq_true_eq] at *
    grind
  · intro a b
    simp only [decide_eq_true_eq]
    grind

#print axioms reference
end PortLaneProjectOrder
