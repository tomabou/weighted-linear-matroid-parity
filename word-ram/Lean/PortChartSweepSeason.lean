import PortChartSweepWeather

/-! After any number of positive pulses, structural steps and complete sweep repairs, every zero-priced cut retains a fence. Therefore the final contact has strictly positive prices on every represented cut. -/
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

variable [DecidableEq P] [LT P] [Std.LawfulOrderLT P] {n m p : Nat}

theorem Check.phase (watch : Check sc u s w z u₁ p) (base : OpenPhase sc u s w) :
    OpenPhase sc u z u₁ := by
  cases watch with
  | stay => exact base
  | clock h closed step pos => exact base.keep (.move h closed step pos)

omit [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem Check.weather (watch : Check sc u s w z u₁ p) (base : OpenPhase sc u s w)
    (old : Weather s w) : Weather z u₁ := by
  cases watch with
  | stay => exact old
  | clock h _ _ pos => exact .paid (old.season.shifted h base.forward pos)

omit [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem Repair.after (fix : Repair sc u w s z k) (base : OpenPhase sc u s w)
    (old : Weather s w) : OpenPhase sc u z w ∧ Weather z w := by
  cases fix with
  | free => exact ⟨base,old⟩
  | sweep trail =>
    have ready := trail.phase base
    exact ⟨ready,trail.weather ready.forward old⟩

theorem Travel.weather (trail : Travel sc u s w z u₁ n p m)
    (base : OpenPhase sc u s w) (old : Weather s w) :
    OpenPhase sc u z u₁ ∧ Weather z u₁ ∧ Contact z := by
  induction trail with
  | finish watch hit => exact ⟨watch.phase base,watch.weather base old,hit⟩
  | proceed watch h q step fix _ ih =>
    have fresh := (watch.weather base old).next h q step
    have marked := h.keep (.zero h.base step)
    have after := fix.after marked fresh
    exact ih after.1 after.2

theorem Travel.season (trail : Travel sc u s w z u₁ n p m)
    (base : OpenPhase sc u s w) (paid : w.paidAll) :
    Season z u₁ := (trail.weather base (.paid paid)).2.1.season

theorem Travel.paid (trail : Travel sc u s w z u₁ n p m)
    (base : OpenPhase sc u s w) (paid : w.paidAll) :
    u₁.paidAll := by
  obtain ⟨h,old,_,_,hit,_⟩ := trail.weather base (.paid paid)
  exact old.season.atMeet h.base.armed.ready.live hit

#print axioms Travel.weather
#print axioms Travel.season
#print axioms Travel.paid
end Sweeper
end Exit
end PortChart
