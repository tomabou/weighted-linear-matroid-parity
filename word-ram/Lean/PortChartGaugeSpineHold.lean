import PortChartGaugeSpinePass

/-! The actual inverse minor retains all dummy donors. Every validated gauge visit preserves its nonsingularity; no survey or pivot selection condition is imposed. -/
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

namespace Reopen
open ParityConnectGate (Below Laminar)
open ForestLine.Executable (Roster)
variable {g : ForestLine.Executable.Shelf F}

namespace Gauge
open ForestLine.Executable (Shelf)
open ForestLine.CutShear (triangle shifted)
open ParityProjection (perform turn clears)
open ParityTight (sep_symm)
variable {routes : Nat→List Nat} {origin : Lex P} {x y : Nat}

namespace Spine
open ForestLine.Executable (Proposal)
open ParityPeelPass (Gate)
open ParityShieldTerm (floorCost)
open ParityShieldDet (Uses)
open ParityBR (Graph)
variable {Q : Type} [IntModule Q] [LE Q] [LT Q] {d : Proposal F Q}
  {G : Graph Nat} {A M : Nat→Nat→F} {rs X Y R : List Nat} {es : List (Nat×Nat)}

structure Panel (g : Tray F) (w : Books P) (X Y R : List Nat) : Prop where
  axes : (X++Y).Perm (R++ends w.ds)
  nd : (X++Y).Nodup
  square : X.length=Y.length
  rows : g.D⊆X
  cols : g.E⊆Y
  free : ParityRank.Free g.M X Y
  pay : price w.p (X++Y)=price w.q w.cs
  odd : ∀ k∈w.cs,pop (w.sets k) (X++Y)%2=1

variable (a₀ : Panel g w X Y R)
include a₀

omit [DecidableEq F] [LE P] [DecidableLE P] in
theorem Panel.edit (outside : w.sets k y=false) (inside : w.sets k (tip w k)=true)
    (place : (w.link k).1∈g.D ∧ (w.link k).2∈g.E) (r : Nat) :
    Panel (step g w k r y) w X Y R := by
  refine ⟨a₀.axes,a₀.nd,a₀.square,a₀.rows,a₀.cols,?_,a₀.pay,a₀.odd⟩
  let z : Nat→Nat→F := fun _ _=>0
  have rep : Represents z [] [] [] X Y g.M z := ⟨a₀.free,by simp,by simp⟩
  have nd := (List.nodup_append.mp a₀.nd).2.1
  refine (ParityInsertFlow.project rep nd (op w k r y) ⟨?_,?_⟩).pivot
  · change y≠tip w k
    intro e
    exact Bool.false_ne_true (outside.symm.trans (e ▸ inside))
  simp only [op,tip]
  split
  · exact a₀.rows place.1
  exact a₀.cols place.2

omit [DecidableEq F] [LE P] [DecidableLE P] in
theorem Panel.fold {xs : List Nat} (outside : ∀i∈xs,w.sets k i=false)
    (inside : w.sets k (tip w k)=true)
    (place : (w.link k).1∈g.D ∧ (w.link k).2∈g.E) (r : Nat) :
    Panel (run g w k r xs) w X Y R := by
  induction xs generalizing g with
  | nil => exact a₀
  | cons y ys ih =>
    exact ih (a₀.edit (outside _ List.mem_cons_self) inside place r)
      (fun _ m=>outside _ (List.mem_cons_of_mem _ m)) place

variable (v : Vault sc u g w) [DecidableEq P]
include v

theorem Panel.forward (pick : Pick F) (k : Nat) :
    Panel (visit w pick g k) w X Y R := by
  unfold visit
  cases pick g k with
  | none => exact a₀
  | some r =>
    by_cases e : accepts g w k r=true
    · simp only [ite_eq_left e]
      have m := (test.mp e).key
      apply a₀.fold _ (exclusive v m).2 (endsOf v m) r
      intro i hi
      simpa only [Bool.not_eq_true'] using (List.mem_filter.mp hi).2
    simpa only [ite_eq_right e] using a₀

variable [Std.IsLinearOrder P] [OrderedAdd P]
theorem Panel.walk (pick : Pick F) (ks : List Nat) :
    Panel (traverse w pick g ks) w X Y R := by
  induction ks generalizing g with
  | nil => exact a₀
  | cons k ks ih =>
    exact ih (a₀.forward v pick k) (advance v pick k).vault

theorem Panel.reach {a : Tray F} {pick : Pick F} {ks : List Nat}
    (hit : Reached w pick g a ks) : Panel a w X Y R := by
  obtain ⟨before,_,rfl⟩ := hit
  exact a₀.walk v pick before

#print axioms Panel.edit
#print axioms Panel.walk
#print axioms Panel.reach
end Spine
end Gauge
end Reopen
end Exit
end PortChart

