import PortChartLocalExit
import ForestGrounded
import ForestDirectLedger

/-! The executable forest's Grounded shelf and Ledger already carry all matrix, support and DF2 facts consumed at termination. Even with nonempty auxiliary axes, the remaining obligations are just the dynamic charge invariant and zero defects. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {i j k l r c a b : Nat}


namespace Exit
open ForestLine.Executable (Desk)
open ParityDefect (defect)
open PortRelease (Archive)
variable {a : Desk F P} {ds : Pairs Nat} {S : Nat → Nat → Bool} {q p : Nat → Lex P}
    {cs buds : List Nat} {d : Bid}

omit [IntModule P] [LE P] [DecidableLE P] in
theorem grounded {s : ForestLine.Executable.Shelf F}
    (g : s.Grounded (normalized u) u.rows (ends (graph u))) (layout : s.Layout ds) :
    Shelf u s.B s.N s.D s.E s.M s.K := by
  refine ⟨g.part,g.real,g.table,g.sparse.1,?_⟩
  rw [layout.1,layout.2,dr,dc,List.length_map,List.length_map]

theorem ledger (g : a.shelf.Grounded (normalized u) u.rows (ends (graph u)))
    (layout : a.shelf.Layout ds) (dual : a.Ledger S q cs p buds)
    (c : Charges sc u a.shelf.B a.shelf.N a.shelf.D a.shelf.E S q cs p) :
    Feasible sc u a.shelf.B a.shelf.N a.shelf.D a.shelf.E a.shelf.M a.shelf.K S q cs p :=
  ⟨grounded g layout,c,dual.nonneg,dual.dual⟩

variable [Std.IsLinearOrder P]

theorem deskReady {r : RollKernel.Recipe .rect (2*k) (4*k+1)}
    (g : a.shelf.Grounded (normalized u) u.rows (ends (graph u)))
    (layout : a.shelf.Layout ds) (dual : a.Ledger S q cs p buds)
    (c : Charges sc u a.shelf.B a.shelf.N a.shelf.D a.shelf.E S q cs p)
    (even : u.m%2=0) (done : defect a.shelf.B (graph u)=0)
    (saved : Archive r.tab u d a.shelf.B x)
    (ret : Nat) (front gap : Program)
    (pc : x.pc=addr (PortRelease.before r ret front gap)) (empty : x.result=[])
    (dim : x.index (StencilPort.header r.tab)=64*u.n) :
    PortTrueExit.Ready r ret front gap sc u x :=
  (ledger g layout dual c).ready even done saved ret front gap pc empty dim

#print axioms ledger
#print axioms deskReady
end Exit
end PortChart
