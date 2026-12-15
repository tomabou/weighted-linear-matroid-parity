import PortChartSweepRun
import PortChartBarrier

/-! Laminar order and both directions of protected tip/bud links survive every individual strict shear, every swept block of edits, and a complete accelerated forward trace. -/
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

variable {n p m : Nat}

omit [Std.IsLinearOrder P] [OrderedAdd P] in
theorem Visit.cabinet (v : Visit sc u w s i z) (old : Cabinet s w) : Cabinet z w := by
  cases v with
  | skip => exact old
  | @edit r h e key =>
    have a := h.armed.ready.live
    exact ⟨old.top,fun _ m=>old.kept.sheared (op:=s.desk.clearOp i r) h.ports
      h.escrow.toNetwork a.sparse key (e.scrubDifferent a) (e.scrubOuter a) e.hit m⟩

omit [Std.IsLinearOrder P] [OrderedAdd P] in
theorem Pass.cabinet (trail : Pass sc u w s xs z) (old : Cabinet s w) : Cabinet z w := by
  induction trail with
  | stop => exact old
  | more v _ ih => exact ih (v.cabinet old)

omit [Std.IsLinearOrder P] [OrderedAdd P] in
theorem Repair.cabinet (fix : Repair sc u w s z k) (old : Cabinet s w) : Cabinet z w := by
  cases fix with
  | free => exact old
  | sweep trail => exact trail.cabinet old

variable [DecidableEq P] [LT P] [Std.LawfulOrderLT P]

omit [LT P] [Std.LawfulOrderLT P] [DecidableEq P] in
theorem Check.cabinet (watch : Check sc u s w z u₁ p) (old : Cabinet s w) :
    Cabinet z u₁ := by
  cases watch with
  | stay => exact old
  | clock => exact old.shift _

theorem Travel.cabinet (trail : Travel sc u s w z u₁ n p m) (old : Cabinet s w) :
    Cabinet z u₁ := by
  induction trail with
  | finish watch _ => exact watch.cabinet old
  | proceed watch h _ step fix _ ih =>
    exact ih (fix.cabinet ((watch.cabinet old).next h.base step))

#print axioms Visit.cabinet
#print axioms Travel.cabinet
end Sweeper
end Exit
end PortChart
