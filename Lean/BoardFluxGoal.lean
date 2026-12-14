import BoardFluxGarden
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

open ParityBridge ParityInsertAug ParityNonzero ParityConnectPivot
  PortChart.Boundary ParityBud
open ParityPivotDual (col)
open ParityShieldPort (depth)
namespace Boundary
variable {b : Proposal F (Lex P)} {v : Nat→Lex P} {M : Nat→Nat→F}
  {side : Bool} {o : Option Nat}
  (a : h.Contact sc u) (pkt : Packet h.board M v)
  (z : Origin h.board side i x o)

open PortPivot Flow
local notation "B" => h.board
local notation "W" => reserve h.board
local notation "T₀" => tip h.ledger k
local notation "D₀" => bud h.ledger k
variable {N : Nat→Nat→F} {g : Tray F} {r : Nat}
  (zero : Zero h.board v)
  (mk : k∈h.board.new) (busy : h.Busy u)
  (p : Folios sc u h.front h.ledger routes)
  (both : Double h.front.desk.shelf h.ledger)



def KeptRaw (h : Harvest F P) (M N : Nat→Nat→F) (v : Nat→Lex P) :=
  ∀{x y},Raw h.board M x y→h.board.amount x y=amt h.board v x+amt h.board v y→
    (∀i∈h.board.new,h.board.zones i x=h.board.zones i y ∧
      x≠bud (reserve h.board) i ∧ y≠bud (reserve h.board) i)→Raw h.board N x y

def StablePost (h : Harvest F P) (u : Input F P) (routes : Nat→List Nat)
    (N : Nat→Nat→F) (v : Nat→Lex P) :=
  ∀{x y},x∈h.board.rows++h.board.cols→y∈h.board.rows++h.board.cols→Raw h.board N x y→
      h.board.amount x y=amt h.board v x+amt h.board v y→
      ((reserve h.board).wires (h.restarted u routes).desk).edge x y

structure Guarded (h : Harvest F P) (u : Input F P) (routes : Nat→List Nat)
    (M N : Nat→Nat→F) (v : Nat→Lex P) : Prop where
  ret : Retreat h N v
  kept : KeptRaw h M N v
  stable : StablePost h u routes N v
end Boundary


#print axioms Boundary.Guarded
end PortChart.Exit
