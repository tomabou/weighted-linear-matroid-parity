import PortChartBoundaryTariff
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

theorem into (pkt : Packet b M v) (m : i∈b.Y++b.T) :
    i∈b.target ∧ amt b v i= -v i := by
  have left:=pkt.exchange.fresh _ m
  have right:=pkt.exchange.parts.choose_spec.2.symm.subset (List.mem_append_right _ m)
  refine ⟨right,?_⟩
  unfold amt PortChart.Boundary.moved col
  rw [ite_eq_left right,ite_eq_right left]

theorem fromSlot (ann : Annotated b G) (pkt : Packet b M v) (m : i∈b.X++b.C) :
    i∈surround b ∧ i∉b.target ∧ amt b v i= -v i := by
  have ⟨left,right⟩:=source pkt.exchange ann.sized.1 m
  refine ⟨List.mem_append_left _ left,right,?_⟩
  unfold amt PortChart.Boundary.moved col
  rw [ite_eq_right right,ite_eq_left left]

include a pkt mk
theorem turn (zero : Zero (B) v)
    (off : (B).zones k y=false) (hit : Raw (B) M (D₀) y)
    (fee : (B).amount (D₀) y=amt (B) v (D₀)+amt (B) v y) :
    ∃ i∈((B).X++(B).C)++((B).Y++(B).T),(B).zones k i=true ∧
      Touch ((B).installed (B).matching) (T₀) i ∧
      Raw (B) M i y ∧ (B).amount i y=amt (B) v i+amt (B) v y := by
  have ann:=a.annotation
  have inT:=(oldEnds a mk).1
  have bill:=raised a pkt mk off fee
  have cut:=ParityAugPrice.on_path ann.d ann.plan
  obtain ⟨m,l,r⟩:=tables a pkt zero
  rcases gatePair a mk with ⟨st,sd,act⟩|⟨st,sd,act⟩
  · have mt : (T₀)∈(B).X++(B).C:=List.mem_append_left _ st
    have md : (D₀)∈(B).Y++(B).T:=List.mem_append_left _ sd
    obtain ⟨_,wide,ny,h₀⟩:=Or.resolve_left hit (fun q=>q.2.2.1 (into pkt md).1)
    have dy : (D₀)≠y := fun eq=>ny (eq ▸ (into pkt md).1)
    have v₀ : y∈contraZone (B):=List.mem_filter.mpr ⟨wide,decide_eq_true ny⟩

    obtain ⟨i,mi,on,edge,nz,q⟩:=
      TightTable.relay l mt md v₀ inT off act (fun _ mx=>onlyTip (side:=true) a mk (cut.1 st) mx) dy h₀ bill
    have ⟨xi,pay⟩:=into pkt mi
    refine ⟨i,List.mem_append_right _ mi,on,.inl edge,.inr ⟨xi,wide,ny,nz⟩,?_⟩
    rw [pay];exact q
  have mt : (T₀)∈(B).Y++(B).T:=List.mem_append_left _ st
  have md : (D₀)∈(B).X++(B).C:=List.mem_append_left _ sd
  obtain ⟨my,_,_,h₀⟩:=Or.resolve_right hit (fun q=>(fromSlot ann pkt md).2.1 q.1)
  have dy : (D₀)≠y := fun eq=>(fromSlot ann pkt md).2.1 (eq.symm ▸ my)

  have nz : contra M (D₀) y≠0 := by change -M y (D₀)≠0;grind only
  obtain ⟨i,mi,on,edge,h₁,q⟩:=
    TightTable.relay r mt md my inT off act (fun _ mx=>onlyTip (side:=false) a mk (cut.2 st) mx) dy nz bill
  have ⟨xi,ni,pay⟩:=fromSlot ann pkt mi
  have present : M y i≠0 := by change -M y i≠0 at h₁;grind only
  refine ⟨i,List.mem_append_left _ mi,on,.inr edge,.inl ⟨my,xi,ni,present⟩,?_⟩
  rw [pay];exact q

#print axioms into
#print axioms fromSlot
#print axioms turn
end PortChart.Exit.Boundary
