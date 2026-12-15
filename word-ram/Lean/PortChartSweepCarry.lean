import PortChartSweepHook
import PortChartSweepSeason

/-! An invariant of the generic side-data accumulator holds along the computed run. Every callback receives the actual predecessor certificate, including equal-time season and nested-cut cabinet. -/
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

variable [DecidableEq P] [LT P] [Std.LawfulOrderLT P]
variable {X : Type} {x : X} {p n : Nat} {op : Frontline F P → Books P → X → X}
    {I : Frontline F P → Books P → X → Prop}

structure Equipped (sc : Scalars P) (u : Input F P) (I : Frontline F P → Books P → X → Prop)
    (s : Frontline F P) (w : Books P) (x : X) : Prop where
  ready : OpenPhase sc u s w
  cab : Cabinet s w
  weather : Weather s w
  datum : I s w x

namespace Equipped
variable (hooks : Hook sc u op I) (h : Equipped sc u I s w x)
include hooks h

theorem check (watch : Check sc u s w z u₁ p) : Equipped sc u I z u₁ x := by
  refine ⟨watch.phase h.ready,watch.cabinet h.cab,watch.weather h.ready h.weather,?_⟩
  cases watch with
  | stay => exact h.datum
  | clock _ closed timed pos => exact hooks.clock h.ready h.cab h.weather.season h.datum closed timed pos

theorem next (q : Clear s) (step : s.next=some z) :
    Equipped sc u I z (w.next s) (op s w x) :=
  ⟨h.ready.keep (.zero h.ready.base step),h.cab.next h.ready.base step,
    h.weather.next h.ready q step,hooks.next h.ready h.cab h.weather.season h.datum q step⟩

omit [LT P] [Std.LawfulOrderLT P] in
theorem sweep (fix : Repair sc u w s z k) : Equipped sc u I z w x := by
  have post := fix.after h.ready h.weather
  refine ⟨post.1,fix.cabinet h.cab,post.2,?_⟩
  cases fix with
  | free => exact h.datum
  | sweep trail => exact hooks.sweep h.ready h.cab h.weather.season h.datum trail

theorem track (n : Nat) (c : Clear s) :
    let z := run sc n s w
    Equipped sc u I z.1 z.2 (record op sc n s w x) := by
  induction n generalizing s w x with
  | zero =>
    obtain ⟨_,watch⟩ := verify h.ready
    exact h.check hooks watch
  | succ n ih =>
    obtain ⟨_,watch⟩ := verify h.ready
    have q := (watch.shape h.ready c).2.1
    have equipped := h.check hooks watch
    rw [run,record]
    cases step : (poll sc s w).1.next with
    | none => exact equipped
    | some z =>
      obtain ⟨_,fix,_,clean,_⟩ := repair equipped.ready q step
      have mid := equipped.next hooks q step
      have post := mid.sweep hooks fix
      exact ih post clean
end Equipped

theorem carry (hooks : Hook sc u op I) (base : OpenPhase sc u s w) (clear : Clear s)
    (cab : Cabinet s w) (paid : w.paidAll) (init : I s w x) :
    let z := solve sc s w
    I z.1 z.2 (record op sc (3*s.width) s w x) := by
  have start : Equipped sc u I s w x := ⟨base,cab,.paid paid,init⟩
  exact (start.track hooks (3*s.width) clear).datum

theorem carryFromPhysical {T : TensorBlocks.Table} {program : Cmd} {D : Job F P}
    {y : Ctrl F P} (h : PortWeighted.Started T program D y)
    (hooks : Hook D.sc D.u op I)
    (init : I (PortLaunch.frontline D.u D.sc T y) (initial D.u y) x) :
    let s := PortLaunch.frontline D.u D.sc T y
    let w := initial D.u y
    let z := solve D.sc s w
    I z.1 z.2 (record op D.sc (3*s.width) s w x) := by
  refine carry hooks (OpenPhase.actual h) ?_ (Cabinet.empty rfl) ?_ init
  · intro i r ok;exact nomatch ok.2.2
  intro k m;exact nomatch m

#print axioms Equipped.track
#print axioms carry
#print axioms carryFromPhysical
end Sweeper
end Exit
end PortChart
