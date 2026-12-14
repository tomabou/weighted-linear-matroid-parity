import BoardFluxReplay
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



/-- The virtual extension preserves every exterior annihilator through
    the actual sequence of signed repairs.  No restriction on the
    relative prices of the old and new gate donors is used. -/
theorem guarded (a : h.Contact sc u) (pkt : Packet h.board M v)
    (zero : Zero h.board v) (stable : Stable h.board M v)
    (busy : h.Busy u) (p : Folios sc u h.front h.ledger routes) :
    ∃N,Guarded h u routes M N v := by
  obtain ⟨N,q⟩:=replayTrail a pkt (replayStart a pkt zero stable busy p)
    (reserve h.board).cs.reverse
  have final : Replay a M v (h.restarted u routes).desk.shelf N := by
    change Replay a M v (post h routes) N
    rw [postEq]
    exact q
  exact ⟨N,Grid.retreat a pkt final.book final.shell.sym final.fees,final.fixed,
    Tucked.finalized a pkt final.agree final.shell.sym⟩

/-- Executable contact plus its archived geometric chart gives the
    required ambient witness and the equality-only retreat on all keys. -/
theorem opened (a : h.Contact sc u) (busy : h.Busy u)
    (p : Folios sc u h.front h.ledger routes)
    (both : Double h.front.desk.shelf h.ledger) :
    ∃M v N,Packet h.board M v ∧ Zero h.board v ∧ Stable h.board M v ∧
      Guarded h u routes M N v := by
  obtain ⟨M,v,pkt,z,st⟩:=normalized a busy p both
  obtain ⟨N,g⟩:=guarded a pkt z st busy p
  exact ⟨M,v,N,pkt,z,st,g⟩
#print axioms guarded
end Boundary


#print axioms Boundary.opened
end PortChart.Exit
