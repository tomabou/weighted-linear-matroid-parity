import FiveScanFast
import FiveStoreLayout
import FiveScanCost

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
An adaptive client sees individual entries and entire scan outcomes.
Its next edit, its price frame and even the length of its computation
may depend on previous replies. The dense trace is a specification.
This module charges storage operations separately from client code.
-/
namespace FiveAdaptive
open Lean.Grind FiveStore FiveStoreBudget FiveStoreLayout FiveScan

inductive Plan (F Q O : Type) where
  | done (z : O)
  | edit (o : Op F) (next : Plan F Q O)
  | read (i j : Nat) (next : F → Plan F Q O)
  | scan (inner : Bool) (g : ParityGuard.Frame Nat Nat Q) (xs : List Nat)
      (cap : Option Q) (next : Outcome Nat Q → Plan F Q O)

abbrev Job (F Q : Type) := Task Nat Nat Q F

structure Log (F Q O : Type) where
  value : O
  edits : List (Op F) := []
  queries : List (Nat × Nat) := []
  outer : List (Job F Q) := []
  inner : List (Job F Q) := []

variable {F Q O : Type}

def recordJob (inside : Bool) (a : Job F Q) (l : Log F Q O) :=
  if inside then {l with inner := a :: l.inner} else {l with outer := a :: l.outer}

theorem preserve (i : Bool) (a : Job F Q) (l : Log F Q O) :
    (recordJob i a l).edits = l.edits := by cases i <;> rfl

variable [Field F] [DecidableEq F] [IntModule Q] [LE Q] [DecidableLE Q]

def job (g : ParityGuard.Frame Nat Nat Q) (xs : List Nat) (A : Mat F) (a : Option Q) :
    Job F Q :=
  ⟨g,xs,fun i j => if i ∈ xs ∧ j ∈ xs ∧ g.pos i = true ∧ g.pos j = false then A i j else 0,a⟩

omit [DecidableEq F] [IntModule Q] [LE Q] [DecidableLE Q] in
theorem support (g : ParityGuard.Frame Nat Nat Q) (xs : List Nat) (A : Mat F) (a : Option Q) :
    FiveScan.Support (job g xs A a) := by
  intro i j h
  simp only [job] at *
  split at h
  · assumption
  · contradiction

def model (A : Mat F) : Plan F Q O → Log F Q O
  | .done z => {value := z}
  | .edit o p =>
    let l := model (dense A o) p
    {l with edits := o :: l.edits}
  | .read i j k =>
    let l := model A (k (A i j))
    {l with queries := (i,j)::l.queries}
  | .scan i g xs a k =>
    let job := job g xs A a
    recordJob i job (model A (k (FiveScan.run job)))

variable [LT Q] [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]

/-- No trace or future commands are supplied to the buffered execution. -/
def play (b : Nat) (s : Store F) : Plan F Q O → Option (O × Store F × Nat)
  | .done z => some (z,s,0)
  | .edit o p => (tick b s o).bind fun r =>
    (play b r.1 p).map fun z => (z.1,z.2.1,r.2+z.2.2)
  | .read i j k => play b s (k (eval s i j))
  | .scan _ g xs a k => play b s (k (FiveScanFast.run (job g xs (eval s) a)).1)

theorem replay {b k : Nat} {s t : Store F} (p : Plan F Q O)
    (h : FiveStoreBudget.run b s (model (eval s) p).edits = some (t,k)) :
    play b s p = some ((model (eval s) p).value,t,k) := by
  induction p generalizing s k with
  | done z =>
    simp only [model,FiveStoreBudget.run,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  | read i j f ih => exact ih _ h
  | scan i g xs a f ih =>
    rw [model,preserve] at h
    rw [play,(FiveScanFast.agree _).1]
    cases i <;> exact ih _ h
  | edit o p ih =>
    simp only [model,FiveStoreBudget.run] at h
    rw [play]
    cases e : tick b s o with
    | none => simp [e] at h
    | some z =>
      simp only [e,Option.bind_some,←(tick_spec e).1] at h ⊢
      cases eq : FiveStoreBudget.run b z.1 (model (eval z.1) p).edits with
      | none => simp [eq] at h
      | some w =>
        simp only [eq,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
        rw [ih (k:=w.2) (s:=z.1) (by rw [eq,←h.1]),Option.map_some,model]
        simp only [h.2,(tick_spec e).1]

theorem execute {b : Nat} (pos : 0 < b) (A : Mat F) (p : Plan F Q O)
    (layout : Separate empty (model A p).edits)
    (piv : Pivots A (model A p).edits) :
    ∃ t k, play b (initial A) p = some ((model A p).value,t,k) ∧
      eval t = (model A p).edits.foldl dense A ∧ width t < b ∧
      k*b ≤ adds (model A p).edits + forced (model A p).edits*b := by
  obtain ⟨t,k,h,f⟩ := certified pos layout piv
  have w := replay (b:=b) (k:=k) (s:=initial A) (t:=t) p (by rw [initial_exact]; exact h)
  rw [initial_exact] at w
  exact ⟨t,k,w,f⟩

#print axioms preserve
#print axioms support
#print axioms replay
#print axioms execute
end FiveAdaptive
