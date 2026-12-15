import PortPivotProducer
import PortDispatchSteps
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
A deterministic transcript extension for the pivot probe. The zero
case logs one observed read. A valid pivot appends one outer product,
whose vectors are taken from the *pre*-exchange dictionary, and counts
its automatic rotation. Both the next store and the next reset count
are determined here, not supplied to the machine.
-/
namespace PortPivotBook
open Lean.Grind PortPrefix PortBill PortRankLedger PortBufferLedger
open FiveStore (Store initial eval)
open FiveStoreBudget (run tick rotate)
open FiveBound (width)

variable {F P : Type} [Field F] [DecidableEq F]
  {s : Store F} {v : Book F P} {n m d r : Nat}

def held (n : Nat) (v : Book F P) (s : Store F) :=
  run (width n) (initial v.initial) v.log.edits=some (s,v.resets)

def record (n : Nat) (v : Book F P) (s : Store F) (d r : Nat) : Book F P :=
  if eval s d r=0 then {v with log := { v.log with queries := v.log.queries ++ [(d,r)] }}
  else {v with log := {v.log with edits := v.log.edits ++ [FivePivot.op (eval s) d r]},
               resets := v.resets + (rotate (width n) (FivePivot.install s d r)).2}

def result (n : Nat) (s : Store F) (d r : Nat) :=
  if eval s d r=0 then s else (rotate (width n) (FivePivot.install s d r)).1

theorem grows (n : Nat) (v : Book F P) (s : Store F) (d r : Nat) :
    Extends v (record n v s d r) ∧ size (record n v s d r)=size v+1 := by
  unfold record
  split
  · refine ⟨⟨rfl,List.prefix_refl _,⟨[(d,r)],rfl⟩,List.prefix_refl _,List.prefix_refl _⟩,?_⟩
    simp only [size,List.length_append,List.length_cons,List.length_nil]
    omega
  refine ⟨⟨rfl,⟨[_],rfl⟩,List.prefix_refl _,List.prefix_refl _,List.prefix_refl _⟩,?_⟩
  simp only [size,List.length_append,List.length_cons,List.length_nil]
  omega

theorem observed (h : held n v s) (e : eval s d r=0) :
    Observed n v (record n v s d r) s d r := by
  rw [record,if_pos e]
  exact ⟨rfl,rfl,rfl,rfl,rfl,h⟩

theorem added (h : held n v s) (e : eval s d r≠0) :
    Added n v (record n v s d r) s (FivePivot.op (eval s) d r) := by
  rw [record,if_neg e]
  exact ⟨rfl,rfl,h⟩

theorem stored (h : held n v s) (d r : Nat) :
    held n (record n v s d r) (result n s d r) := by
  by_cases e : eval s d r=0
  · rw [record,if_pos e,result,if_pos e]
    exact h
  have go : tick (width n) s (FivePivot.op (eval s) d r)=
      some ((rotate (width n) (FivePivot.install s d r)).1,
        (rotate (width n) (FivePivot.install s d r)).2) := rfl
  have k := (added h e).result go
  rw [held,result,if_neg e,record,if_neg e]
  rw [record,if_neg e] at k
  exact k

theorem pivot (n : Nat) (e : eval s d r≠0) :
    eval (result n s d r)=FiveGraft.pivot (eval s) d r := by
  rw [result,if_neg e,FiveStoreBudget.rotate_exact,FivePivot.install_eq e]

theorem still (n : Nat) (e : eval s d r=0) : result n s d r=s := if_pos e

theorem semantics (h : held n v s) (d r : Nat) :
    eval (result n s d r)=(record n v s d r).log.edits.foldl FiveStore.dense v.initial := by
  have e := FiveStoreBudget.exact_run (stored h d r)
  have h0 := (grows n v s d r).1.same
  rw [FiveStore.initial_exact,←h0] at e
  exact e

theorem exchange {B C : FiveStore.Mat F} {R : List Nat}
    (n : Nat) (p : FiveGraftBasis.Dictionary R B C (eval s)) (mem : d∈R) (e : eval s d r≠0) :
    FiveGraftBasis.Dictionary R (FiveGraftBasis.exchangeB B C d r)
      (FiveGraftBasis.exchangeN B C d r) (eval (result n s d r)) := by
  rw [pivot n e]
  exact FiveGraftBasis.exchange p mem e

variable [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]

theorem certified (h : held n v s) (schedule : Nonempty
    (PortTrace.Schedule (lines m n) (physical n) (record n v s d r).log)) :
    Certified m n (record n v s d r) := ⟨schedule,_,stored h d r⟩

#print axioms grows
#print axioms stored
#print axioms semantics
#print axioms exchange
#print axioms certified
end PortPivotBook
