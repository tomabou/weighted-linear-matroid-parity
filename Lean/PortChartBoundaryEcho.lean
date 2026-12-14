import PortChartBoundaryOne
import PortChartBoundaryRetreat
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

open ParityRank ForestLine.CutShear

variable {N : Nat→Nat→F}
include a pkt mk
theorem echo (ret : Retreat h N v)
    (off : (B).zones k y=false) (spare : y≠bud (reserve (B)) k)
    (hit : Raw (B) N (D₀) y)
    (fee : (B).amount (D₀) y=amt (B) v (D₀)+amt (B) v y) :
    ∃ i∈((B).X++(B).C)++((B).Y++(B).T),(B).zones k i=true ∧
      Touch ((B).installed (B).matching) (T₀) i ∧
      Raw (B) N i y ∧ (B).amount i y=amt (B) v i+amt (B) v y := by
  have ann:=a.annotation
  have bill:=raised a pkt mk off fee
  have cut:=ParityAugPrice.on_path ann.d ann.plan
  have nn : ∀k∈(B).cs,0≤(B).p k:=fun _ m=>(a.paid _ m).1
  have sharp (z) (pre : (B).amount (T₀) z ≤ v (T₀)+v z)
      (post : (B).amount z y ≤ -v z+amt (B) v y) :
      (B).amount z y= -v z+amt (B) v y := by
    have tr : (B).amount (T₀) y ≤ (B).amount (T₀) z+(B).amount z y :=
      triangle (S:=(B).zones) nn _ _ _
    grind only
  have nd : (((B).X++(B).C)++((B).Y++(B).T)).Nodup := ParityAugment.disjoint ann.plan.labels
  rcases gatePair a mk with ⟨st,sd,act⟩|⟨st,sd,act⟩
  · have mt : (T₀)∈(B).X++(B).C:=List.mem_append_left _ st
    have md : (D₀)∈(B).Y++(B).T:=List.mem_append_left _ sd
    obtain ⟨_,wide,ny,h₀⟩:=Or.resolve_left hit (fun q=>q.2.2.1 (into pkt md).1)
    have v₀ : y∈contraZone (B):=List.mem_filter.mpr ⟨wide,decide_eq_true ny⟩
    have eq:=ret.fromRow _ mk st _ v₀ off spare bill
    obtain ⟨i,mi,ne,edge,nz⟩:=different (List.nodup_append.mp nd).2.1 eq md act h₀
    have on:=onlyTip (side:=true) a mk (cut.1 st) (ann.extendedCut.2.2.2 mi) ne edge
    have ⟨xi,pay⟩:=into pkt mi
    refine ⟨i,List.mem_append_right _ mi,on,.inl edge,.inr ⟨xi,wide,ny,nz⟩,?_⟩
    rw [pay]
    exact sharp _ (directed (side:=true) pkt (ann.extendedCut.2.2.1 mt)
      (ann.extendedCut.2.2.2 mi) edge) (ret.left i mi _ v₀ nz)
  have mt : (T₀)∈(B).Y++(B).T:=List.mem_append_left _ st
  have md : (D₀)∈(B).X++(B).C:=List.mem_append_left _ sd
  obtain ⟨my,_,_,h₀⟩:=Or.resolve_right hit (fun q=>(fromSlot ann pkt md).2.1 q.1)
  have eq:=ret.fromCol _ mk st _ my off spare bill
  obtain ⟨i,mi,ne,edge,nz⟩:=different (List.nodup_append.mp nd).1 eq md act h₀
  have on:=onlyTip (side:=false) a mk (cut.2 st) (ann.extendedCut.2.2.1 mi) ne edge
  have ⟨xi,ni,pay⟩:=fromSlot ann pkt mi
  refine ⟨i,List.mem_append_left _ mi,on,.inr edge,.inl ⟨my,xi,ni,nz⟩,?_⟩
  rw [pay]
  exact sharp _ (directed (side:=false) pkt (ann.extendedCut.2.2.2 mt)
    (ann.extendedCut.2.2.1 mi) edge) (ret.right i mi _ my nz)

#print axioms echo
end PortChart.Exit.Boundary
