import PortChartSweepOne

/-! Top-down sweep. Exactly one visit per raw axis, and at most one shear per visit. The result has no forward parent/sender contact at any slack, not merely no tight contact. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open ForestLine.Executable.Desk (Response)
open ParityGuard (Closed)
open ParityDefect (single defect)
variable {s z y : Frontline F P} {u₁ u₂ : Books P} {response : Response}

namespace Sweeper
open Potential (rank)
variable [Std.IsLinearOrder P] [OrderedAdd P]
variable {xs : List Nat}

def before (s : Frontline F P) (i j : Nat) := decide (lane s i ≤ lane s j)

def order (s : Frontline F P) := s.desk.shelf.axes.mergeSort (before s)

def scan : Frontline F P → List Nat → Frontline F P
  | s,[] => s
  | s,i::xs => scan (probe s i) xs

def sweep (s : Frontline F P) := scan s (order s)

inductive Pass (sc : Scalars P) (u : Input F P) (w : Books P) :
    Frontline F P → List Nat → Frontline F P → Prop
  | stop {s : Frontline F P} (h : Station sc u s w) (q : s.desk.s.Calm s.desk.shelf.M) :
      Pass sc u w s [] s
  | more {s z y : Frontline F P} {i : Nat} {xs : List Nat}
      (v : Visit sc u w s i z) (tail : Pass sc u w z xs y) : Pass sc u w s (i::xs) y

theorem pass (h : Station sc u s w) (q : s.desk.s.Calm s.desk.shelf.M) (xs : List Nat) :
    Pass sc u w s xs (scan s xs) := by
  induction xs generalizing s with
  | nil => exact .stop h q
  | cons i xs ih =>
    have v := visit h q i
    exact .more v (ih v.after.1 v.after.2)

namespace Pass
variable (trail : Pass sc u w s xs z)
include trail

omit [Std.IsLinearOrder P] [OrderedAdd P] in
theorem after : Station sc u z w ∧ z.desk.s.Calm z.desk.shelf.M := by
  induction trail with
  | stop h q => exact ⟨h,q⟩
  | more _ _ ih => exact ih

omit [Std.IsLinearOrder P] [OrderedAdd P] in
theorem keep (old : Clean s j) (first : ∀ i∈xs,lane s j≤lane s i) : Clean z j := by
  induction trail with
  | stop => exact old
  | more v _ ih =>
    apply ih (v.keep old (first _ List.mem_cons_self))
    rw [v.lanes]
    exact fun _ i=>first _ (List.mem_cons_of_mem _ i)

omit [Std.IsLinearOrder P] [OrderedAdd P] in
theorem all (sorted : xs.Pairwise (fun i j=>lane s i≤lane s j)) :
    ∀ i∈xs,Clean z i := by
  induction trail with
  | stop => exact fun _ m=>False.elim (List.not_mem_nil m)
  | more v rest ih =>
    obtain ⟨first,ok⟩ := List.pairwise_cons.mp sorted
    intro i m
    rcases List.mem_cons.mp m with rfl|late
    · exact rest.keep v.clear (by rw [v.lanes];exact first)
    exact ih (by rw [v.lanes];exact ok) _ late

omit [Std.IsLinearOrder P] [OrderedAdd P] in
theorem structural : z.desk.s=s.desk.s ∧ z.mark=s.mark ∧ z.pool=s.pool ∧
    z.desk.shelf.axes=s.desk.shelf.axes ∧ z.desk.shelf.B=s.desk.shelf.B ∧
    rank z.desk z.mark=rank s.desk s.mark := by
  induction trail with
  | stop => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | more v _ ih =>
    obtain ⟨l,m,r,p,b,h⟩ := ih
    obtain ⟨l',m',r',p',b',h'⟩ := v.structural
    exact ⟨l.trans l',m.trans m',r.trans r',p.trans p',b.trans b',h.trans h'⟩

theorem phase (h : OpenPhase sc u s w) : OpenPhase sc u z w := by
  induction trail with
  | stop => exact h
  | more v _ ih => exact ih (v.phase h)

theorem tight (eq : sep w.sets w.q w.cs j k=w.p j+w.p k) :
    z.desk.shelf.M j k=s.desk.shelf.M j k := by
  induction trail with
  | stop => rfl
  | more v _ ih => exact ih.trans (v.tight eq)

end Pass

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [Std.IsLinearOrder P] [OrderedAdd P] in
theorem scheduling (s : Frontline F P) :
    (order s).Pairwise (fun i j=>lane s i≤lane s j) ∧
      (order s).Perm s.desk.shelf.axes := by
  have trans (a b c : Nat) (x : before s a b=true) (y : before s b c=true) :
      before s a c=true :=
    _root_.decide_eq_true (Nat.le_trans (_root_.of_decide_eq_true x) (_root_.of_decide_eq_true y))
  have total (a b : Nat) : (before s a b || before s b a)=true :=
    Bool.or_eq_true_iff.mpr ((Nat.le_total (lane s a) (lane s b)).imp _root_.decide_eq_true _root_.decide_eq_true)
  have p := List.pairwise_mergeSort trans total s.desk.shelf.axes
  exact ⟨p.imp (fun h=>_root_.of_decide_eq_true h),List.mergeSort_perm _ _⟩

theorem doneOnce (h : Station sc u s w) (q : s.desk.s.Calm s.desk.shelf.M) :
    Pass sc u w s (order s) (sweep s) ∧ Clear (sweep s) ∧ (order s).length=s.width := by
  have a := pass h q (order s)
  obtain ⟨sorted,perm⟩ := scheduling s
  refine ⟨a,?_,perm.length_eq⟩
  intro i r ok
  have present : i∈(scan s (order s)).desk.shelf.axes := a.after.1.armed.ready.live.live ok.1
  rw [a.structural.2.2.2.1] at present
  exact a.all sorted _ (perm.mem_iff.mpr present) r ok

#print axioms doneOnce
#print axioms Pass.tight
#print axioms Pass.phase
end Sweeper
end Exit
end PortChart
