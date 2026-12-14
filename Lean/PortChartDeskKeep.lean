import PortChartDeskExit
import ForestTurnReady

/-! Both executable no-price-change direct transitions transport the full local stopping invariant, including odd-cut total and signed real-pair costs. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {r : Nat}


namespace Exit
open ForestLine.Executable (Desk)
variable {a : Desk F P} {ds : Pairs Nat} {S : Nat → Nat → Bool} {q p : Nat → Lex P}
    {cs buds : List Nat} {d y : Nat} [Std.IsLinearOrder P] [OrderedAdd P]
    (g : a.shelf.Grounded (normalized u) u.rows (ends (graph u)))
    (layout : a.shelf.Layout ds) (dual : a.Ledger S q cs p buds)
    (pay : Charges sc u a.shelf.B a.shelf.N a.shelf.D a.shelf.E S q cs p)
    (v : a.LiveState sc) (o : a.Oriented)

include g layout dual pay v o in
theorem scrub (direct : a.Direct y r)
    (aux : a.s.entry y∈a.shelf.D ∨ a.s.entry y∈a.shelf.E) (marked : a.s.entry y∈buds) :
    let s := (a.scrub y r).shelf
    Feasible sc u s.B s.N s.D s.E s.M s.K S q cs p :=
  ledger (Desk.scrubGrounded v o direct g aux) layout (dual.cleared v direct marked).1 pay

include g layout dual pay v o in
theorem swing (turn : a.s.Turning sc d r) (hit : ForestLine.Touch a.shelf.M r d)
    (aux : d∈a.shelf.D ∨ d∈a.shelf.E) (marked : d∈buds) :
    let s := (a.swing d r).shelf
    Feasible sc u s.B s.N s.D s.E s.M s.K S q cs p :=
  ledger (v.swingGrounded o turn hit g aux) layout (dual.turned turn marked).1 pay

#print axioms scrub
#print axioms swing
end Exit
end PortChart
