import ParityProjection

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Two parts of the repeated-inner-search argument. First, a watched nonzero
entry which reaches equality cannot disappear in a stable search made solely
of previously scheduled equality grafts. Second, when each nonfinal step
has a merge at one of its two ends, the entire forest pays for all steps.
There is no assumption that an individual parent has one dual update.
-/
namespace ParityInner
open Lean.Grind ParityProjection

section Stability
variable {V F P : Type} [DecidableEq V] [Field F]
  [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P]
  [OrderedAdd P] [DecidableLE P]

theorem inert (A : V → V → F) (e : Op V)
    (hz : A (parent e).1 (parent e).2 = 0) : perform A e = A := by
  funext i j
  cases he : e.row <;>
    simp only [perform, parent, he, Bool.false_eq_true, ↓reduceIte, turn, col] at hz ⊢ <;>
    split <;> first | rfl | rw [hz, Field.div_eq_mul_inv]; grind

theorem stable {A : V → V → F} {h : V → P} {W : V → V → Prop} {es : List (Op V)}
    (tr : Trace h W A es) (u : P) (gs : List (Op V))
    (scheduled : ∀ f ∈ gs, f ∈ es ∧ W (parent f).1 (parent f).2 ∧
      h (parent f).1 + h (parent f).2 = u) :
    runAll (trial h u A es) gs = trial h u A es := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨hg,hw,ht⟩ := scheduled g List.mem_cons_self
    have hz := trial_clear tr hg hw u (by grind)
    unfold runAll
    rw [List.foldl_cons, inert _ _ hz]
    exact ih (fun z hmem => scheduled z (List.mem_cons_of_mem g hmem))

/-- Conditional one-step progress. A stable completed search with no watched
edge at equality is incompatible with an edge event that determined u. -/
theorem progress {A : V → V → F} {h : V → P} {W : V → V → Prop} {es : List (Op V)}
    (tr : Trace h W A es) (u : P) (gs : List (Op V))
    (scheduled : ∀ f ∈ gs, f ∈ es ∧ W (parent f).1 (parent f).2 ∧
      h (parent f).1 + h (parent f).2 = u)
    (event : ∃ i j, W i j ∧ h i + h j = u ∧ runAll A es i j ≠ 0)
    (closed : ∀ i j, W i j → h i + h j = u →
       runAll (trial h u A es) gs i j = 0) : False := by
  obtain ⟨i,j,he,ht,hn⟩ := event
  have hc := closed i j he ht
  rw [stable tr u gs scheduled, clip tr he u (by grind)] at hc
  exact hn hc
end Stability

/-- A parent's search log. Entry i counts genuine merges in search i.
Every nonfinal update goes between two searches. -/
inductive Separated : List Nat → Prop where
  | empty : Separated []
  | last (a : Nat) : Separated [a]
  | more {a b : Nat} {xs} : 0 < a+b → Separated (b::xs) → Separated (a::b::xs)

theorem one_parent {xs : List Nat} (h : Separated xs) :
    xs.length ≤ 1 + 2*xs.sum := by
  have aux : ∀ ys : List Nat, Separated ys → ∀ a zs, ys = a::zs →
      ys.length+a ≤ 1+2*ys.sum := by
    intro ys hs
    induction hs with
    | empty => simp
    | last a => simp; omega
    | @more a b xs hab _ ih =>
      intro x zs he
      have := ih b xs rfl
      simp only [List.cons.injEq] at he
      simp only [List.length_cons,List.sum_cons] at *
      omega
  cases xs with
  | nil => simp
  | cons a xs => have := aux (a::xs) h a xs rfl; omega

def calls (logs : List (List Nat)) := (logs.map List.length).sum
def merges (logs : List (List Nat)) := (logs.map List.sum).sum

theorem forest (logs : List (List Nat)) (good : ∀ xs ∈ logs, Separated xs) :
    calls logs ≤ logs.length + 2*merges logs := by
  induction logs with
  | nil => simp [calls,merges]
  | cons xs logs ih =>
    have hu := one_parent (good xs List.mem_cons_self)
    have hv := ih (fun ys hy => good ys (List.mem_cons_of_mem xs hy))
    simp only [calls,merges,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

/-- If a single uninterrupted run starts with s blocks, a step consuming
at least two blocks to make one reduces their count by at least one. -/
inductive Balance : Nat → Nat → Nat → Nat → Prop where
  | start : Balance 0 0 0 0
  | insert {added count live moves k : Nat} :
      Balance added count live moves → Balance (added+k) count (live+k) (moves+1)
  | combine {added count live moves k : Nat} : Balance added count live moves →
      2 ≤ k → k ≤ live → Balance added (count+1) (live-k+1) (moves+1)
  | drop {added count live moves k : Nat} : Balance added count live moves →
      k ≤ live → Balance added count (live-k) (moves+1)

theorem paid_merges {added count live moves : Nat} (h : Balance added count live moves) :
    count+live ≤ added := by
  induction h <;> omega

theorem all_updates {added live moves : Nat} (logs : List (List Nat))
    (good : ∀ xs ∈ logs, Separated xs)
    (hb : Balance added (merges logs) live moves) :
    calls logs ≤ logs.length + 2*added := by
  have := forest logs good
  have := paid_merges hb
  omega

/-- Stronger accounting for the equality-only procedure: every search
after the first in a given parent consumes a genuine merge. -/
def Following (xs : List Nat) := ∀ a ∈ xs.tail, 1 ≤ a

theorem positive_sum (xs : List Nat) (h : ∀ a ∈ xs, 1 ≤ a) :
    xs.length ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun u hu => h u (List.mem_cons_of_mem x hu))
    rw [List.length_cons,List.sum_cons]
    omega

theorem row_following (xs : List Nat) (h : Following xs) :
    xs.length ≤ 1 + xs.sum := by
  cases xs with
  | nil => simp
  | cons a ys =>
    have ht := positive_sum ys h
    rw [List.length_cons,List.sum_cons]
    omega

theorem following_forest (logs : List (List Nat))
    (h : ∀ xs ∈ logs, Following xs) :
    calls logs ≤ logs.length + merges logs := by
  induction logs with
  | nil => simp [calls,merges]
  | cons xs logs ih =>
    have hu := row_following xs (h xs List.mem_cons_self)
    have hv := ih (fun ys hy => h ys (List.mem_cons_of_mem xs hy))
    simp only [calls,merges,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem sharp {added live moves : Nat} (logs : List (List Nat))
    (good : ∀ xs ∈ logs, Following xs)
    (hb : Balance added (merges logs) live moves) :
    calls logs + live ≤ logs.length + added := by
  have := following_forest logs good
  have := paid_merges hb
  omega

#print axioms inert
#print axioms stable
#print axioms progress
#print axioms one_parent
#print axioms forest
#print axioms paid_merges
#print axioms all_updates
#print axioms positive_sum
#print axioms row_following
#print axioms following_forest
#print axioms sharp
end ParityInner
