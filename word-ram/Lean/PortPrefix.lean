import PortAdaptive
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
No pre-existing finite adaptive plan is required here. A checkpoint
contains the four actual streams generated so far and the actual number
of resets of the buffered store. Appending a nonempty piece strictly
increases the scan coordinate. This will supply the well-founded measure
for a phase whose number of steps is not known in advance.
-/
namespace PortPrefix
open Lean.Grind PortBill
open PhaseMachine (Bill)
open ParityPrice (Lex)
open FiveStoreBudget (run tick adds)
open FiveScanCost (total)
open FiveIndexCost (paths)

variable {F P : Type}

structure Book (F P : Type) where
  initial : FiveStore.Mat F
  log : FiveAdaptive.Log F (Lex P) Unit
  resets : Nat

def size (v : Book F P) :=
  v.log.edits.length + v.log.queries.length + v.log.outer.length + v.log.inner.length

structure Extends (v w : Book F P) : Prop where
  same : v.initial = w.initial
  edits : v.log.edits <+: w.log.edits
  reads : v.log.queries <+: w.log.queries
  outer : v.log.outer <+: w.log.outer
  inner : v.log.inner <+: w.log.inner

theorem sum_more {α : Type} (f : α → Nat) {xs ys : List α} (h : xs <+: ys) :
    (xs.map f).sum ≤ (ys.map f).sum := by
  obtain ⟨z,rfl⟩ := h
  simp

variable [Field F] [DecidableEq F]

theorem resets_more {s t t' : FiveStore.Store F} {k j b : Nat} {xs ys : List (FiveStore.Op F)}
    (h : xs <+: ys) (old : run b s xs = some (t,k)) (new : run b s ys = some (t',j)) : k ≤ j := by
  obtain ⟨zs,rfl⟩ := h
  induction xs generalizing k j s with
  | nil =>
    rw [run] at old
    cases old
    omega
  | cons x xs ih =>
    rw [run] at old
    rw [List.cons_append,run] at new
    cases e : tick b s x with
    | none => rw [e] at old; contradiction
    | some z =>
      rw [e,Option.bind_some] at old new
      cases a : run b z.1 xs with
      | none => rw [a] at old; contradiction
      | some p =>
        obtain ⟨tt,kk⟩ := p
        rw [a,Option.map_some] at old
        cases old
        cases c : run b z.1 (xs ++ zs) with
        | none => rw [c] at new; contradiction
        | some q =>
          obtain ⟨tt',kk'⟩ := q
          rw [c,Option.map_some] at new
          cases new
          exact Nat.add_le_add_left (ih a c) _

variable [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]
  [Std.IsLinearOrder P] [OrderedAdd P] {m n : Nat} {v w : Book F P}

structure Certified (m n : Nat) (v : Book F P) : Prop where
  schedule : Nonempty (PortTrace.Schedule (lines m n) (physical n) v.log)
  stored : ∃ t, run (FiveBound.width n) (FiveStore.initial v.initial) v.log.edits =
      some (t,v.resets)

def tab (n : Nat) (v : Book F P) := invoice (physical n) v.resets v.log

/-- Reserved table initialization is collected only at finalization.
All other costs are charged on first appearance. -/
def spent (n : Nat) (v : Book F P) : Bill :=
  {tab n v with scan := (tab n v).scan - (physical n)^2}

omit [Std.IsLinearOrder P] [OrderedAdd P] in
theorem exact (c : Certified m n v) :
    ∃ t, run (FiveBound.width n) (FiveStore.initial v.initial) v.log.edits =
      some (t,v.resets) ∧ FiveStore.eval t = v.log.edits.foldl FiveStore.dense v.initial := by
  obtain ⟨t,ht⟩ := c.stored
  refine ⟨t,ht,?_⟩
  simpa only [FiveStore.initial_exact] using FiveStoreBudget.exact_run ht

theorem bounded (hm : 0 < m) (le : m ≤ n) (c : Certified m n v) : (tab n v).LE (ceiling n) := by
  obtain ⟨hg,space⟩ := dimensions hm le
  obtain ⟨hist⟩ := c.schedule
  obtain ⟨_,ht⟩ := c.stored
  exact bill (Nat.lt_of_lt_of_le hm le) (PortTrace.counts hist hg space)
    (FiveStoreBudget.initial_bound ht)

omit [DecidableEq P] in
theorem below (n : Nat) (v : Book F P) : (spent n v).LE (tab n v) :=
  ⟨Nat.sub_le _ _,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩

theorem spent_bound (hm : 0 < m) (le : m ≤ n) (c : Certified m n v) :
    (spent n v).LE (ceiling n) := by
  obtain ⟨a,b,d,e⟩ := bounded hm le c
  exact ⟨Nat.le_trans (below n v).1 a,b,d,e⟩

theorem progress (hn : 0 < n) (a : Certified m n v) (b : Certified m n w) (h : Extends v w) :
    (spent n v).LE (spent n w) ∧
    (size v < size w → (spent n v).scan < (spent n w).scan) := by
  obtain ⟨t,u⟩ := a.stored
  obtain ⟨t',u'⟩ := b.stored
  rw [h.same] at u
  have resets := resets_more h.edits u u'
  have factors : adds v.log.edits ≤ adds w.log.edits := sum_more _ h.edits
  have jobs : FiveBill.touches v.log.edits ≤ FiveBill.touches w.log.edits := sum_more _ h.edits
  have out : total v.log.outer ≤ total w.log.outer := sum_more _ h.outer
  have inn : total v.log.inner ≤ total w.log.inner := sum_more _ h.inner
  have pth : paths v.log.outer + paths v.log.inner ≤ paths w.log.outer + paths w.log.inner :=
    Nat.add_le_add (sum_more _ h.outer) (sum_more _ h.inner)
  have read := h.reads.length_le
  have edit := h.edits.length_le
  have o := h.outer.length_le
  have i := h.inner.length_le
  have c := Nat.add_le_add o i
  have count := Nat.mul_le_mul_left (physical n) c
  have positive : 0 < physical n := Nat.mul_pos (by decide) hn
  refine ⟨⟨?_,factors,resets,pth⟩,?_⟩
  · simp only [spent,tab,invoice,visits]
    omega
  · intro growth
    unfold size at growth
    by_cases rise : v.log.outer.length + v.log.inner.length <
        w.log.outer.length + w.log.inner.length
    · have strictly := Nat.mul_lt_mul_of_pos_left rise positive
      simp only [spent,tab,invoice,visits]
      omega
    · simp only [spent,tab,invoice,visits]
      omega

section Debit

def diff (endBill startBill : Bill) : Bill :=
  ⟨endBill.scan - startBill.scan,endBill.factors - startBill.factors,
    endBill.rebuilds - startBill.rebuilds,endBill.index - startBill.index⟩

theorem avail (a b : Bill) : (diff a b).LE a :=
  ⟨Nat.sub_le _ _,Nat.sub_le _ _,Nat.sub_le _ _,Nat.sub_le _ _⟩

theorem last {a b z : Bill} (h : b.LE z) : (diff b a).LE (diff z a) := by
  simp only [Bill.LE,diff] at *
  omega

theorem carry {a b z : Bill} (step : a.LE b) (ok : b.LE z) :
    ((diff b a).add (diff z b)).LE (diff z a) := by
  simp only [Bill.LE,diff,Bill.add] at *
  omega

end Debit
#print axioms exact
#print axioms bounded
#print axioms progress
#print axioms carry
end PortPrefix
