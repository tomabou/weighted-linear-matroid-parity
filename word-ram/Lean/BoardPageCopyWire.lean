import BoardPageCopyHeight
import PortChartBoundaryGeodesic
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



variable {d : Option Nat}
include a
theorem oldMask (r : Origin h.board side i x o) (k : Nat) :
    h.board.zones k x=h.ledger.sets k x :=
  h.ledger.oldZone (a:=h.front.desk) (baseAxis a r) _

theorem shadowMem (n : k∈h.board.new) (s : Bool) : shadow h.board s k∈h.sites := by
  cases s
  · exact List.mem_append_right _ (srcC a.annotation n)
  exact List.mem_append_left _ (srcR a.annotation n)

theorem shadowMate (n : k∈h.board.new) (s : Bool) :
    h.board.matching (shadow h.board s k)=shadow h.board (!s) k := by
  cases s
  · exact (a.annotation.only.1.row _ (srcR a.annotation n)).2.1
  rfl

theorem shadowSite (n : k∈h.board.new) (ext : h.board.zones k (copies h.board side k)=false) :
    h.crossSite k (shadow h.board side k) := by
  let b := h.board
  have cur := shadowMem a n side
  have opp := shadowMem a n (!side)
  have inside := splitMasks a.annotation n side
  have flip := foldSide a.annotation n side
  have other := splitMasks a.annotation n (!side)
  have on : b.zones k (shadow b side k)=true := by
    cases e : b.zones k (shadow b side k)
    · exact False.elim (inside (ext.trans e.symm))
    rfl
  have off : b.zones k (shadow b (!side) k)=false := by
    have raw : b.zones k (copies b (!side) k)=true := by
      cases e : b.zones k (copies b (!side) k)
      · exact False.elim (flip (ext.trans e.symm))
      rfl
    cases e : b.zones k (shadow b (!side) k)
    · rfl
    exact False.elim (other (raw.trans e.symm))
  refine ⟨cur,(h.ledger.oldZone (a:=h.front.desk) (a.onShelf cur) _).symm.trans on,?_⟩
  rw [shadowMate a n]
  exact (h.ledger.oldZone (a:=h.front.desk) (a.onShelf opp) _).symm.trans off

include pkt
theorem baseWire (mk : k∈h.board.cs)
    (r : Origin h.board side i x o) (c : Origin h.board (!side) j y d)
    (on : h.board.zones k i=true) (off : h.board.zones k j=false)
    (hit : panel h.board side i j≠0) (fee : h.board.amount i j=v i+v j) :
    (h.ledger.wires h.front.desk).edge x y := by
  have ⟨_,_,sum,touch⟩ := distance a.annotation mk r c on off hit
  have A := basePay a pkt r
  have B := basePay a pkt c
  refine ⟨?_,?_⟩
  · cases side
    · exact .inr touch
    exact .inl touch
  have same : h.board.amount x y=sep h.ledger.sets h.ledger.q h.ledger.cs x y :=
    h.ledger.zonesSep (a:=h.front.desk) (baseAxis a r) (baseAxis a c)
  rw [←same]
  change _=h.board.a x+h.board.a y
  grind only

#print axioms shadowSite

end Boundary


#print axioms Boundary.baseWire
end PortChart.Exit
