import BoardFluxAnchor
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

include a mk p both prior d on hit busy c no adm
theorem spikeChoice : Compensates h k ∨ ∃n,Child h.ledger n k ∧ n∈(B).new ∧
    l≠n ∧ (B).matching T₀=bud h.ledger n := by
  obtain ⟨_,Z⟩ := a.originalZone p both prior mk
  have t:=a.newTip mk
  have ti:=(Z.docket.both Z.slot).1
  have yOn : h.ledger.sets k ((B).matching T₀)=true := by
    cases off : h.ledger.sets k ((B).matching T₀) with
    | true => rfl
    | false =>
      have h₁:= (a.exposedTerminal busy p mk ⟨t,ti,off⟩).2
      exact False.elim <| h₁ (by rw [Z.docket.fromTip Z.slot];change (_:P)-_=0;grind only)
  rcases Z.bifurcate yOn (a.coverBefore busy p both prior mk c no) with e|⟨n,r,y⟩|⟨n,r,y⟩
  · exact False.elim (a.oldMatch.non _ t e.symm)
  · exact .inl (a.selectedTip busy p both prior mk c no t r y)
  have m:=a.oldMatch.maps _ t
  change (B).matching T₀∈h.sites at m
  rw [y] at m
  refine .inr ⟨n,r,(a.atDisk r.key Slice.outer).mp m,?_,y⟩
  intro e
  subst n
  have edge:=a.oldMatch.edge _ t
  change (h.ledger.wires h.front.desk).edge T₀ ((B).matching T₀) at edge
  rw [y] at edge
  obtain ⟨i,f,diff,_⟩:=a.donorSibling busy p both prior mk c no adm
  have kc:=(a.visitedFee mk).1
  by_cases same:l=j
  · subst j
    exact anchorOther a mk p both prior d on hit ((childrenContact a kc).mp f)
      diff.symm edge
  exact anchorOther a mk p both prior d on hit ((childrenContact a kc).mp c) same edge

end Boundary


#print axioms Boundary.spikeChoice
end PortChart.Exit
