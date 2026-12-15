import PortChartBoundaryRestore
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

open PortChart.Copies
variable {m : Nat→Nat}

theorem projectedPair (ann : Annotated b G)
    (pair : Pair (b.installed b.matching) (b.X++b.C) (b.Y++b.T) m)
    (site : x∈b.X++b.Y) :
    m x=b.matching x ∨ ∃l∈b.new,∃s₀,m x=copies b s₀ l ∧ b.matching x=shadow b s₀ l := by
  let c := ParityInstall.copies ann.schedule ann.only.1
  have old := ParityAugment.transfer (ParityInstall.same ann.schedule b.M) ann.only
  have choice : b.C=b.T.map c.row := by
    rw [Proposal.T,List.map_map]
    exact List.map_congr_left (fun p hp=>(ann.schedule.key p hp).symm)
  have nd : ((b.X++b.C)++(b.Y++b.T)).Nodup:=ParityAugment.disjoint ann.plan.labels
  rw [choice] at nd
  obtain ⟨back,d⟩:=labelled c nd
  have full := pair
  rw [choice] at full
  rcases List.mem_append.mp site with mx|mx
  · have e:=d.projected old full (List.mem_append_left _ mx)
    rcases List.mem_append.mp (pair.row _ (List.mem_append_left _ mx)).1 with left|right
    · exact .inl (projected ann pair mx left rfl).symm
    obtain ⟨p,mp,hp⟩:=List.mem_map.mp right
    obtain ⟨l,ml,rfl⟩:=List.mem_map.mp mp
    unfold Proposal.T at right
    rw [Copies.srcC,ite_eq_left right,Copies.srcR,ite_eq_left mx,←hp] at e
    exact .inr ⟨l,ml,false,hp.symm,congrArg b.matching e.symm⟩
  have ⟨start,inv⟩:=pair.col _ (List.mem_append_left _ mx)
  rcases List.mem_append.mp start with left|right
  · have eq:=projected ann pair left mx inv
    have invol:=(ann.only.1.row _ left).2.1
    rw [eq] at invol
    exact .inl invol.symm
  have f:=d.projected old full ((full.col _ (List.mem_append_left _ mx)).1)
  obtain ⟨p,mp,hp⟩:=List.mem_map.mp right
  obtain ⟨l,ml,rfl⟩:=List.mem_map.mp mp
  have t : (b.active l).row∈b.T:=List.mem_map.mpr ⟨_,current ml,rfl⟩
  have h₀ : c.row (b.active l).row=m x := (ann.schedule.key _ (current ml)).trans hp
  rw [inv,Copies.srcC,ite_eq_right (d.notT mx),←h₀,d.copyR t] at f
  exact .inr ⟨l,ml,true,hp.symm,f⟩

variable (one : Only (h.board.installed h.board.matching)
  (h.board.X++h.board.C) (h.board.Y++h.board.T) m)
include a pkt zero one

theorem alignedPair (mx : x∈h.sites) :
    ∀l∈(B).cs,(B).zones l x=(B).zones l (m x) := by
  have rows : (B).X++(B).C⊆(B).src:=a.annotation.extendedCut.2.2.1
  have cols : (B).Y++(B).T⊆(B).beforeCols++(B).T:=a.annotation.extendedCut.2.2.2
  have prices : ParityCopyDual.Good ((B).installed (B).matching) ((B).X++(B).C)
      ((B).beforeCols++(B).T) (B).amount v := fun _ mi=>pkt.fe _ (rows mi)
  have nd : (((B).X++(B).C)++((B).Y++(B).T)).Nodup:=ParityAugment.disjoint a.annotation.plan.labels
  have sideEq (z) (mz : z∈(B).X++(B).C):=
    (flat (S:=(B).zones) a.paid prices cols nd one zero mz).2
  change x∈(B).X++(B).Y at mx
  rcases List.mem_append.mp mx with l|r
  · exact sideEq _ (List.mem_append_left _ l)
  obtain ⟨l,inv⟩:=one.1.col _ (List.mem_append_left _ r)
  intro k mk
  have eq:=sideEq _ l k mk
  rw [inv] at eq
  exact eq.symm

#print axioms projectedPair
#print axioms alignedPair
end PortChart.Exit.Boundary
