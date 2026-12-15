import PortChartBoundaryBurn
import BoardPageReentry
import BoardEscortsAgain
import BoardFluxGuard
/-! Localizing reentry to the parent-tip case, with no extra assumptions on
old child allocation, strictness, or the orientation of the pivot. -/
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

open Flow
variable {xs ys : List Nat} {α β γ : Nat→F}

variable (stable : Stable h.board M v)
  {n m₀ : Nat} {side₀ : Bool} {ξ η : Lex P}
  (quiet : Hushed h N v) (fees : Tight h.board.amount (amt h.board v) N)
local notation "TK" => tip (reserve h.board) k


include a busy p both prior
theorem flames (old : Escorts h.ledger routes)
    (last : ∀{M:Nat→Nat→F} {v:Nat→Lex P} {k j l x:Nat}, Packet h.board M v →
      Zero h.board v → k∈h.board.new → Child (reserve h.board) j k →
      ¬Slice.Lead (h.restarted u routes) (reserve h.board) k j →
      (reserve h.board).stalk j∈nextRoutes h routes k →
      Child h.ledger l k → h.ledger.sets l x=true →
      (h.ledger.wires h.front.desk).edge x (tip h.ledger k) → Spike h M v k l x) :
    h.Leads u routes := by
  obtain ⟨M,v,N,pkt,zero,stable,guarded⟩:=opened a busy p both
  intro k mk j c adm
  apply Classical.byContradiction
  intro no
  have eligible:=Escorts.available old prior (a.visitedFee mk).1
  rcases sourceHH a busy p both prior mk c no adm eligible with
    ⟨l,n,x,y,d,e,ne,xi,yi,xy⟩|⟨l,x,d,xi,hit⟩
  · exact no (childrenLead a pkt zero busy p both prior guarded mk c stable d e ne xi yi xy)
  · exact no (paidSpike a pkt zero busy p both prior guarded mk c stable d xi hit
      (last pkt zero mk c no adm d xi hit))

#print axioms flames
end PortChart.Exit.Boundary
