import PortChartBoundaryCompensates
/-! In the auxiliary post chart, the old basis row x is expanded with
the usual + sign. An old nonbasis column y uses a minus sign on removed rows.
No membership in a particular augmented minor is postulated. -/
namespace PortChart.Exit.Boundary
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ParityShieldRound ParityShieldCarry ForestLine.Executable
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

open ParityBridge ParityInsertAug ParityNonzero ParityConnectPivot
  PortChart.Boundary ParityBud
open ParityPivotDual (col)
variable {b : Proposal F (Lex P)} {G : ParityBR.Graph Nat}
  {v n : Nat→Lex P} {A M : Nat→Nat→F} {e r t : Nat}

variable {side : Bool} {o d : Option Nat} {z g : Nat}


open ParityShieldPort (depth)
open PortPivot
variable (a : h.Contact sc u) (pkt : Packet h.board M v)
  (zero : Zero h.board v)
local notation "B" => h.board
local notation "W" => h.ledger
local notation "D₀" => bud h.ledger k
local notation "T₀" => tip h.ledger k
local notation "dep" => depth h.board.zones h.board.p h.board.cs

variable {m : Nat→Nat} {N : Nat→Nat→F}
  (busy : h.Busy u) (p : Folios sc u h.front h.ledger routes)
  (both : Double h.front.desk.shelf h.ledger)
  (prior : Archive u h.front h.ledger routes storage)
  (guarded : Guarded h u routes M N v)
  (mk : k∈h.board.new) (c : Child (reserve h.board) j k)
  (one : Only (h.board.installed h.board.matching) (h.board.X++h.board.C)
    (h.board.Y++h.board.T) m)
local notation "R₀" => reserve h.board
local notation "A₀" => h.restarted u routes


def leftCoeff (b : Proposal F (Lex P)) (x i : Nat) : F :=
  column b.src (b.installed b.matching) x i

def rightCoeff (b : Proposal F (Lex P)) (y i : Nat) : F :=
  if i=y then 1 else if i∈b.src then -(b.installed b.matching i y) else 0

def leftRay (b : Proposal F (Lex P)) (j x i : Nat) : F :=
  if b.zones j i then leftCoeff b x i else 0

def rightRay (b : Proposal F (Lex P)) (l y i : Nat) : F :=
  if b.zones l i then rightCoeff b y i else 0


end PortChart.Exit.Boundary
