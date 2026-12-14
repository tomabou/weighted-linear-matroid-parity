import PortPivotLocal
import StencilPivotQueue
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Ambient dictionary semantics and the *single* prefix book for
a whole pivot stream. Every pre-pivot matrix, factor, live rank,
rotation, and post-pivot matrix is determined recursively here.
-/
namespace PortPivotSeries
open Lean.Grind PortPrefix PortBill PortPivotBook PortPivotLocal
open StencilPivotQueue (Pairs)
open FiveStore (Store Mat eval)
open FiveStoreBudget (rotate)
open FiveBound (width)

variable {F P : Type} [Field F] [DecidableEq F] {s : Store F} {v : Book F P}
  {n N d r : Nat} {xs : Pairs}

def Legal (N : Nat) (A : Mat F) : Pairs → Prop
  | [] => True
  | (d,r)::xs => d<N ∧ r<N ∧ A d r≠0 ∧ Legal N (FiveGraft.pivot A d r) xs

def ambient (A : Mat F) : Pairs → Mat F
  | [] => A
  | (d,r)::xs => ambient (FiveGraft.pivot A d r) xs

def edits (A : Mat F) : Pairs → List (FiveStore.Op F)
  | [] => []
  | (d,r)::xs => FivePivot.op A d r::edits (FiveGraft.pivot A d r) xs

def store (n : Nat) (s : Store F) : Pairs → Store F
  | [] => s
  | (d,r)::xs => store n (result n s d r) xs

def turns (n : Nat) (s : Store F) : Pairs → Nat
  | [] => 0
  | (d,r)::xs => times n s d r+turns n (result n s d r) xs

def book (n : Nat) (v : Book F P) (s : Store F) : Pairs → Book F P
  | [] => v
  | (d,r)::xs => book n (record n v s d r) (result n s d r) xs

omit [DecidableEq F] in
theorem length (A : Mat F) (xs : Pairs) :
    (edits A xs).length=xs.length ∧ FiveBill.touches (edits A xs)=0 ∧
      FiveStoreBudget.adds (edits A xs)=xs.length := by
  induction xs generalizing A with
  | nil => simp [edits,FiveBill.touches,FiveStoreBudget.adds]
  | cons x xs ih =>
    obtain ⟨d,r⟩ := x
    have h := ih (FiveGraft.pivot A d r)
    simp only [edits,List.length_cons,FiveBill.touches,FiveStoreBudget.adds,List.map_cons,
      List.sum_cons,FivePivot.op,FiveBill.cells,FiveStoreBudget.credit] at h ⊢
    omega

theorem agreement (n : Nat) (good : Legal N (eval s) xs) :
    eval (store n s xs)=ambient (eval s) xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨d,r⟩ := x
    have e := PortPivotBook.pivot n good.2.2.1
    rw [ambient,store,←e]
    apply ih
    rw [e];exact good.2.2.2

theorem budget (n : Nat) (s : Store F) (xs : Pairs) :
    turns n s xs * width n + FiveStore.width (store n s xs) ≤
      FiveStore.width s + xs.length := by
  induction xs generalizing s with
  | nil => simp [turns,store]
  | cons x xs ih =>
    obtain ⟨d,r⟩ := x
    have next := ih (result n s d r)
    have paid : times n s d r * width n+FiveStore.width (result n s d r) ≤ FiveStore.width s+1 := by
      by_cases e : eval s d r=0
      · simp [times,result,e]
      rw [times,result,if_neg e,if_neg e]
      exact FiveStoreBudget.rotate_budget _ _
    rw [turns,store,List.length_cons,Nat.add_mul]
    omega

theorem same (h : held n v s) (xs : Pairs) :
    held n (book n v s xs) (store n s xs) := by
  induction xs generalizing s v with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨d,r⟩ := x
    exact ih (stored h d r)

theorem ledger (n : Nat) (v : Book F P) (good : Legal N (eval s) xs) :
    book n v s xs={v with log := {v.log with edits := v.log.edits++edits (eval s) xs}, resets := v.resets+turns n s xs} := by
  induction xs generalizing s v with
  | nil => simp [book,turns,edits]
  | cons x xs ih =>
    obtain ⟨d,r⟩ := x
    have e := PortPivotBook.pivot n good.2.2.1
    have tail : Legal N (eval (result n s d r)) xs := by rw [e];exact good.2.2.2
    rw [book,ih _ tail,e,record,if_neg good.2.2.1,turns,times,if_neg good.2.2.1,edits]
    simp only [List.append_assoc,List.cons_append,List.nil_append,Nat.add_assoc]

theorem extension (n : Nat) (v : Book F P) (good : Legal N (eval s) xs) :
    Extends v (book n v s xs) ∧ size (book n v s xs)=size v+xs.length := by
  rw [ledger n v good]
  refine ⟨⟨rfl,⟨edits (eval s) xs,rfl⟩,List.prefix_refl _,List.prefix_refl _,List.prefix_refl _⟩,?_⟩
  simp only [size,List.length_append,(length (eval s) xs).1]
  omega

variable [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]

theorem certified (h : held n v s)
    (schedule : Nonempty (PortTrace.Schedule (lines N n) (physical n) (book n v s xs).log)) :
    Certified N n (book n v s xs) := ⟨schedule,_,same h xs⟩

#print axioms length
#print axioms agreement
#print axioms budget
#print axioms same
#print axioms ledger
#print axioms extension
#print axioms certified
end PortPivotSeries
