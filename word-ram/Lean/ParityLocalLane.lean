import ParityLocal
import ParityLocalSelect

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Explicit correction lane.  In a trial, the same list drives the
matrix, including cancellations, and the sum of prospective fees. -/
namespace ParityLocalLane
open Lean.Grind ParityProjection ParityGuard ParityLocalCut ParityLocalPivot ParityLocal
variable {P K V F : Type} [IntModule P] [LE P] [Std.IsLinearOrder P] [DecidableLE P]
  {g : Frame V K P} {es : List (Op V)}

def dev (h : V → P) (c q : Option P) (ops : List (Op V)) :=
  ops.filter (fun e => upto c (atTime h e) && inside q (atTime h e))

def lane (h : V → P) (c : Option P) (fee : Op V → Nat) (ops : List (Op V)) : Debits P :=
  (ops.filter (fun e => upto c (atTime h e))).map (fun e => (atTime h e,fee e))

omit [Std.IsLinearOrder P] in
theorem lane_sorted (hs : Ordered g es) (c : Option P) (fee : Op V → Nat) :
    sorted (lane g.h c fee es) := by
  unfold sorted lane
  rw [List.pairwise_map]
  exact List.Pairwise.filter _ hs

omit [Std.IsLinearOrder P] in
theorem payment (h : V → P) (c q : Option P) (fee : Op V → Nat)
    (ops : List (Op V)) :
    ((dev h c q ops).map fee).sum = spent (lane h c fee ops) q := by
  induction ops with
  | nil => rfl
  | cons e es ih =>
    cases ha : upto c (atTime h e) <;> cases hb : inside q (atTime h e) <;>
      simp [dev,lane,spent,sumAt,ha,hb] at * <;> assumption

omit [IntModule P] [LE P] [Std.IsLinearOrder P] [DecidableLE P] in
theorem add (xs ys : Debits P) (p : P → Bool) :
    sumAt (xs ++ ys) p = sumAt xs p + sumAt ys p := by
  induction xs with
  | nil => simp [sumAt]
  | cons a xs ih =>
    simp only [sumAt,List.cons_append,List.map_cons,List.sum_cons] at ih ⊢
    omega

variable [DecidableEq V] [Field F]

theorem run_open (hs : Ordered g es) (A : V → V → F) (c q : Option P)
    (sub : ∀ t, inside q t → upto c t) :
    runAll A (dev g.h c q es) = before g.h q A es := by
  induction es generalizing A with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨lead,tail⟩ := List.pairwise_cons.mp hs
    rw [before]
    split
    · rename_i h
      have eq : dev g.h c q (e::es) = e::dev g.h c q es := by
        simp [dev,h,sub _ h]
      rw [eq]
      exact ih tail _
    · rename_i h
      have eq : dev g.h c q (e::es) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro i hi
        have le : atTime g.h e ≤ atTime g.h i := by
          rcases List.mem_cons.mp hi with he|hi
          · grind
          · exact lead _ hi
        cases q <;> simp [inside] at h ⊢ <;> grind
      rw [eq];rfl

theorem run_closed (hs : Ordered g es) (A : V → V → F) (c : P) (q : Option P)
    (hit : inside q c) :
    runAll A (dev g.h (some c) q es) = trial g.h c A es := by
  induction es generalizing A with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨lead,tail⟩ := List.pairwise_cons.mp hs
    rw [trial]
    split
    · rename_i h
      have hop : inside q (atTime g.h e) := by
        cases q <;> simp [inside] at hit ⊢ <;> grind
      have eq : dev g.h (some c) q (e::es) = e::dev g.h (some c) q es := by
        simp [dev,hop,upto,h]
      rw [eq]
      exact ih tail _
    · rename_i h
      have eq : dev g.h (some c) q (e::es) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro i hi
        have le : atTime g.h e ≤ atTime g.h i := by
          rcases List.mem_cons.mp hi with he|hi
          · grind
          · exact lead _ hi
        simp only [upto,Bool.and_eq_true,decide_eq_true_eq]
        grind
      rw [eq];rfl

variable [DecidableEq K] [DecidableEq F]

def evaluate (b : Frame V K P) (A : V → V → F) (vs : List V) (caps : List P)
    (q : Option P) (batch : List (Op V)) :=
  let ev := events b (runAll A batch) vs caps
  match earliest caps with
  | none => earliest (ev.filter (inside q))
  | some t => if inside q t then earliest ev else earliest (ev.filter (inside q))

theorem evaluate_eq (hs : Ordered g es) (A : V → V → F) (vs : List V)
    (caps : List P) (q : Option P) :
    evaluate g A vs caps q (dev g.h (earliest caps) q es) = clipped g A vs caps es q := by
  unfold evaluate clipped probe
  cases he : earliest caps with
  | none =>
    rw [run_open hs A none q (by simp [upto])]
  | some t =>
    by_cases hop : inside q t
    · rw [run_closed hs A t q hop]
      simp [hop]
    · have sub : ∀ x, inside q x → upto (some t) x := by
        cases q <;> simp [inside,upto] at hop ⊢ <;> grind
      rw [run_open hs A (some t) q sub]
      simp [hop]

#print axioms lane_sorted
#print axioms payment
#print axioms add
#print axioms run_open
#print axioms run_closed
#print axioms evaluate_eq
end ParityLocalLane
