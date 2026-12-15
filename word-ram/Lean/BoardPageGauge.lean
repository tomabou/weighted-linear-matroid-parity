import BoardPageGaugeStep
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
open ForestLine (Touch)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7100
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y : Nat} {L : List Nat}

open PortPivot ParityLayout ParityBridge
open ParityTight (sep_symm)
open Reopen.Gauge.Spine (depths)
open ForestLine.CutShear (triangle)
namespace Reopen.Gauge.Watch
variable {g : Tray F} {r z : Nat} {todo : List Nat}
variable (v : Vault sc u g w) (p : Pivot g w k r)
  (off : w.sets k z=false)
  (tie : sep w.sets w.q w.cs x y = w.p x+w.p y)
  (avoid : w.sets k x=true → w.sets k y=false →
    H w x≠ -(w.p (tip w k)+depths w (tip w k)))
  (other : w.sets k y=true → w.sets k x=false →
    H w y≠ -(w.p (tip w k)+depths w (tip w k)))



def Apart (w : Books P) (todo : List Nat) (x y : Nat) :=
  ∀k∈todo,w.sets k x=true → w.sets k y=false →
    H w x≠ -(w.p (tip w k)+depths w (tip w k))

include v tie
theorem traversed (left : Apart w todo x y) (right : Apart w todo y x) (xs : List Nat) :
    (traverse w (Spine.first w todo) g xs).M x y = g.M x y := by
  induction xs generalizing g with
  | nil => rfl
  | cons k ks ih =>
    change (traverse w (Spine.first w todo) (visit w (Spine.first w todo) g k) ks).M x y=_
    apply (ih (advance v _ k).vault).trans
    by_cases yes : k∈todo
    · unfold visit
      cases Spine.first w todo g k with
      | none => rfl
      | some r =>
        dsimp only
        split
        next b => exact clearFixed v (test.mp b) tie (left k yes) (right k yes)
        rfl
    rw [show visit w (Spine.first w todo) g k=g from Spine.untouched yes]

end Reopen.Gauge.Watch

namespace Harvest.Restart
local notation "B" => (reserve h.board)
local notation "R" => (rack h.board)
local notation "A" => (h.restarted u routes)
variable (start : h.Restart sc u routes)

include start
theorem fixedContact (eq : (B).p x+(B).p y=sep (B).sets (B).q (B).cs x y)
    (near : Watch.Apart (B) h.board.new x y)
    (far : Watch.Apart (B) h.board.new y x) :
    (A).desk.shelf.M x y=(R).M x y := by
  change (post h routes).M x y=_
  rw [postEq]
  exact Watch.traversed start.contact.vault eq.symm near far _

theorem liveContact (_mx : x∈(R).axes) (_my : y∈(R).axes)
    (hit : Touch (R).M x y)
    (eq : (B).p x+(B).p y=sep (B).sets (B).q (B).cs x y)
    (near : Watch.Apart (B) h.board.new x y)
    (far : Watch.Apart (B) h.board.new y x) :
    Touch (A).desk.shelf.M x y := by
  have rev : (B).p y+(B).p x=sep (B).sets (B).q (B).cs y x := by
    rw [sep_symm,AddCommMonoid.add_comm];exact eq
  rw [Touch,start.fixedContact eq near far,start.fixedContact rev far near]
  exact hit
end Harvest.Restart


#print axioms Harvest.Restart.liveContact
end PortChart.Exit
