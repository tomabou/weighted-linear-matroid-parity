import PortChartBoundaryVectors
import BoardFluxWing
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

open ParityPivotDual (diagonal)
open ParityTight (sep_symm)
open Flow

theorem fromRight (y : Nat) (_mi : i∈contraZone b) (nz : rightCoeff b y i ≠ 0) :
    i=y ∨ i∈b.src ∧ b.installed b.matching i y≠0 := by
  by_cases e : i=y
  · exact .inl e
  rw [rightCoeff,ite_eq_right e] at nz
  by_cases q : i∈b.src
  · rw [ite_eq_left q] at nz
    exact .inr ⟨q,fun h=>nz (by rw [h];grind only)⟩
  rw [ite_eq_right q] at nz
  exact (nz rfl).elim

include a pkt
theorem leftCost (mx : x∈(B).src) (mi : i∈(B).target)
    (nz : leftCoeff (B) x i≠0) : (B).amount x i≤v x-amt (B) v i := by
  unfold Proposal.amount amt PortChart.Boundary.moved col
  rw [ite_eq_left mi]
  rcases rowProject mx nz with rfl|⟨ax,nz⟩
  · rw [ite_eq_left mx,ParityPivotDual.diagonal]
    grind only
  rw [ite_eq_right ax]
  have hit:=pkt.fe _ mx _ (active a.annotation mi ax) nz
  unfold Proposal.amount at hit
  grind only

theorem rightCost (my : y∈(B).beforeCols++(B).T) (mi : i∈contraZone (B))
    (nz : rightCoeff (B) y i≠0) : (B).amount y i≤v y-amt (B) v i := by
  have notY : i∉(B).target := of_decide_eq_true (List.mem_filter.mp mi).2
  unfold Proposal.amount amt PortChart.Boundary.moved col
  rw [ite_eq_right notY]
  rcases fromRight y mi nz with rfl|⟨ax,nz⟩
  · have hy : i∉(B).src:=fun q=>(List.nodup_append.mp a.annotation.grid).2.2 _ q _ my rfl
    rw [ite_eq_right hy,ParityPivotDual.diagonal]
    grind only
  rw [ite_eq_left ax,sep_symm]
  have hit:=pkt.fe _ ax _ my nz
  unfold Proposal.amount at hit
  grind only

theorem leftRhs (mx : x∈(B).src) :
    Rhs (B) v j x (v x) (B).target (leftRay (B) j x) := by
  intro i mi nz
  unfold leftRay at nz
  split at nz
  · next on => exact ⟨on,leftCost a pkt mx mi nz⟩
  exact (nz rfl).elim

theorem rightRhs (my : y∈(B).beforeCols++(B).T) :
    Rhs (B) v l y (v y) (contraZone (B)) (rightRay (B) l y) := by
  intro i mi nz
  unfold rightRay at nz
  split at nz
  · next on => exact ⟨on,rightCost a pkt my mi nz⟩
  exact (nz rfl).elim

#print axioms fromRight
#print axioms leftCost
#print axioms rightCost
#print axioms leftRhs
#print axioms rightRhs
end PortChart.Exit.Boundary
