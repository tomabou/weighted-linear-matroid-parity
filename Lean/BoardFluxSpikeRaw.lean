import BoardFluxSpikeChoice
import PortChartBoundarySpike
import PortChartBoundaryLateral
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

variable {xs ys : List Nat} {α β : Nat→F} {ξ η : Lex P} {n f : Nat}


variable (prior : Archive u h.front h.ledger routes storage)
  (guarded : Guarded h u routes M N v)
  (c : Child (reserve h.board) j k)
local notation "A₀" => h.restarted u routes
open Harvest.Contact
open Slice
open PortController (grand)
open ForestLine (coeff)
open ParityPriceRead (Enc)
variable (no : ¬Slice.Lead (h.restarted u routes) (reserve h.board) k j)
  (adm:(reserve h.board).stalk j∈nextRoutes h routes k)
  (d:Child h.ledger l k) (on:h.ledger.sets l x=true)
  (hit:(h.ledger.wires h.front.desk).edge x (tip h.ledger k))
local notation "T₁" => tip (reserve h.board) k
local notation "B₁" => bud h.ledger n

variable (e:Child h.ledger n k) (nn:n∈h.board.new)
  (eq:h.board.matching (tip h.ledger k)=bud h.ledger n)

include a pkt mk zero e eq
theorem spikeRaw : Raw (B) M T₀ B₁ ∧
    (B).amount T₀ B₁=amt (B) v T₀+amt (B) v B₁ := by
  obtain ⟨m,one⟩:=a.installedOnly
  have site:=a.newTip mk
  have mt : m T₀=B₁ := by
    rcases projectedPair a.annotation one.1 site with q|⟨f,mf,s₀,paired,cast⟩
    · exact q.trans eq
    have fc:=(a.visitedFee mf).1
    have z:=alignedPair a pkt zero one site f fc
    have idn:=(color a mk e fc).symm
    rw [eq] at cast
    rw [paired] at z
    exact (splitMasks a.annotation mf s₀ (z.symm.trans (idn.trans (congrArg ((B).zones f) cast)))).elim
  have member : T₀∈((B).X++(B).C)++((B).Y++(B).T) := by
    change T₀∈(B).X++(B).Y at site
    rcases List.mem_append.mp site with r|q
    · exact List.mem_append_left _ (List.mem_append_left _ r)
    exact List.mem_append_right _ (List.mem_append_left _ q)
  have cell:=inversePair a pkt zero one member
  rw [mt] at cell
  exact cell

omit eq in
theorem spikePrice (fee:(B).amount T₀ B₁=amt (B) v T₀+amt (B) v B₁)
    (wire:(h.ledger.wires h.front.desk).edge x T₀) :
    (B).amount x B₁=v x+amt (B) v B₁ := by
  have t:=wireCost a pkt wire
  obtain ⟨_,_,_,_,q⟩:=tipGate a pkt mk
  have align (L:List Nat) (same:∀i∈L,(B).zones i B₁=(B).zones i T₀) :
      sep (B).zones (B).p L x B₁=sep (B).zones (B).p L x T₀ ∧
      sep (B).zones (B).p L T₀ B₁=0 := by
    induction L with
    | nil => exact ⟨rfl,rfl⟩
    | cons i L ih =>
      have s:=same _ (List.mem_cons_self ..)
      have ⟨one,two⟩:=ih (fun _ m=>same _ (List.mem_cons_of_mem _ m))
      simp only [sep,s,one,two,ite_true,true_and];grind only
  have ⟨r,z⟩:=align (B).cs (fun _ mi=>color a mk e mi)
  unfold Proposal.amount at fee t ⊢
  grind only

end Boundary


#print axioms Boundary.spikePrice
end PortChart.Exit
