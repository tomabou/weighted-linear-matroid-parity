import PortChartBoundaryFace
/-! Minimal exterior equations on a virtual (possibly post-gauge)
pivot, retaining the retired coordinates as algebraic witnesses. -/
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
  (zero : Zero h.board v) (mk : k∈h.board.new)
local notation "B" => h.board
local notation "W" => h.ledger
local notation "D₀" => bud h.ledger k
local notation "T₀" => tip h.ledger k
local notation "dep" => depth h.board.zones h.board.p h.board.cs

open ParityRank

structure Retreat (h : Harvest F P) (N : Nat→Nat→F) (v : Nat→Lex P) : Prop where
  left : ∀i∈h.board.Y++h.board.T,∀j∈contraZone h.board,N i j ≠0 →
    h.board.amount i j ≤ -v i+amt h.board v j
  right : ∀i∈h.board.X++h.board.C,∀j∈h.board.target,N j i≠0 →
    h.board.amount i j ≤ -v i+amt h.board v j
  fromRow : ∀ k∈h.board.new, let t:=Reopen.tip h.ledger k; t∈h.board.X → ∀y∈contraZone h.board, h.board.zones k y=false →
      y≠bud (reserve h.board) k → h.board.amount t y=v t+amt h.board v y →
        lin (h.board.Y++h.board.T) (fun j=>h.board.installed h.board.matching t j*N j y)=0
  fromCol : ∀ k∈h.board.new, let t:=Reopen.tip h.ledger k; t∈h.board.Y → ∀y∈h.board.target, h.board.zones k y=false →
      y≠bud (reserve h.board) k → h.board.amount t y=v t+amt h.board v y →
        lin (h.board.X++h.board.C) (fun j=>h.board.installed h.board.matching j t*N y j)=0



end PortChart.Exit.Boundary
