import BoardFluxLock
import PortChartBoundaryFront
import PortChartBoundaryEvery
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



include a mk
theorem currentTag : k∈(W).cs := List.mem_reverse.mpr (List.mem_append_right _ mk)
theorem currentTip : tip (W) k∈(rack (B)).axes :=
  a.vault.scope k (currentTag a mk) _ (exclusive a.vault (currentTag a mk)).2
theorem currentBud : bud (W) k∈(rack (B)).axes :=
  budAxisContact a (a.visitedFee mk).1

omit mk
def grove (a : h.Contact sc u) : Garden where
  cuts := h.board.new
  set := h.board.zones
  t := tip (reserve h.board)
  b := bud (reserve h.board)
  a := tip h.ledger
  z := bud h.ledger
  lam := fun i mi j mj=>a.annotation.scan.lam i (a.visitedFee mi).1 j (a.visitedFee mj).1
  tip := fun i mi=>(maskAxis (B) i (currentTip a mi)).symm.trans (exclusive a.vault (currentTag a mi)).2
  outer := fun i mi=>(maskAxis (B) i (currentBud a mi)).symm.trans (exclusive a.vault (currentTag a mi)).1
  legacy := fun i mi=>(oldEnds a mi).1
  share := by
    intro i mi j mj ne
    exact (maskAxis (B) j (currentTip a mi)).symm.trans
      ((Reopen.shared a.vault (currentTag a mi) (currentTag a mj) ne).symm.trans
        (maskAxis (B) j (currentBud a mi)))
  twin := by
    intro i mi j mj ne
    exact (h.ledger.oldZone (a:=h.front.desk) (a.onShelf (a.newTip mi)) j).trans
      ((OldCross.twinSameContact a (a.visitedFee mj).1 (a.visitedFee mi).1 ne.symm).trans
        (h.ledger.oldZone (a:=h.front.desk) (a.onShelf (a.newBud mi)) j).symm)

include pkt mk
theorem oldBranch (row : (T₀)∈(B).X) :
    (grove a).Line (B).amount (amt (B) v) k (v (T₀)) ((B).Y++(B).T)
      ((B).installed (B).matching (T₀)) := by
  have mt : (T₀)∈originalList (B) true := (ParityAugPrice.on_path a.annotation.d a.annotation.plan).1 row
  refine ⟨mk,?_,⟨?_⟩⟩
  · intro x mx edge
    by_cases eq:x=(D₀)
    · exact .inr eq
    exact .inl (onlyTip (side:=true) a mk mt (a.annotation.extendedCut.2.2.2 mx) eq edge)
  intro x mx edge
  have hit := pkt.fe (T₀) (List.mem_append_left _ mt) x (a.annotation.extendedCut.2.2.2 mx) edge
  rw [(into pkt mx).2]
  change (B).amount (T₀) x ≤ v (T₀) - -v x
  grind only

theorem oldStem (row : (T₀)∈(B).Y) :
    (grove a).Line (B).amount (amt (B) v) k (v (T₀)) ((B).X++(B).C)
      (fun i=>(B).installed (B).matching i (T₀)) := by
  have mt : (T₀)∈originalList (B) false := (ParityAugPrice.on_path a.annotation.d a.annotation.plan).2 row
  refine ⟨mk,?_,⟨?_⟩⟩
  · intro x mx edge
    by_cases eq:x=(D₀)
    · exact .inr eq
    exact .inl (onlyTip (side:=false) a mk mt (a.annotation.extendedCut.2.2.1 mx) eq edge)
  intro x mx edge
  have hit := directed (side:=false) (i:=T₀) (j:=x) pkt (List.mem_append_left _ mt)
    (a.annotation.extendedCut.2.2.1 mx) edge
  rw [(fromSlot a.annotation pkt mx).2.2]
  change (B).amount (T₀) x ≤ v (T₀) - -v x
  grind only
end Boundary


#print axioms Boundary.oldStem
end PortChart.Exit
