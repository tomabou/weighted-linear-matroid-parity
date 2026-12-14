import BoardFluxSpikeTrace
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



/-- An old parent tip in genuine contact with a child forces either a selected
positive-positive pair, or a nonzero raw contribution from another direct
child bud. The latter is either at the fresh parent tip or on the original
child's restricted ray. No choice of matching, surviving contact, or fee
separation is assumed. -/
theorem tipAlternatives (a : h.Contact sc u) (pkt:Packet h.board M v) (zero:Zero h.board v)
    (busy : h.Busy u) (p : Folios sc u h.front h.ledger routes)
    (both : Double h.front.desk.shelf h.ledger)
    (prior : Archive u h.front h.ledger routes storage) (mk : k∈h.board.new)
    (c : Child (reserve h.board) j k) (no:¬Slice.Lead (h.restarted u routes) (W) k j)
    (adm:(W).stalk j∈nextRoutes h routes k)
    (d:Child h.ledger l k) (on:h.ledger.sets l x=true)
    (hit:(h.ledger.wires h.front.desk).edge x (tip h.ledger k)) :
    Spike h M v k l x := by
  rcases spikeChoice a mk busy p both prior c no adm d on hit with paid|⟨n,e,nn,ne,eq⟩
  · exact .inl paid
  refine .inr ⟨n,e,nn,ne,?_⟩
  have ⟨raw,fee⟩:=spikeRaw a pkt zero mk e eq
  have price:=spikePrice a pkt zero mk e fee hit
  obtain ⟨side,mt,g,nd,_⟩:=tipGate a pkt mk
  have mx:=oppositeOld a mt hit.1.symm
  by_cases nil:mix (gates (B) side) [bud h.ledger n] (wing (B) side l x)
      (fun _=>1) (reflected (B) M)=0
  · obtain ⟨i,mi,diff,off,nz,h₁⟩:=spikeTerm a pkt mk p both prior d on hit e eq mx mt g nd raw nil
    have ⟨same,finalFee⟩:=spikeTrace a pkt mk p both prior d on hit e eq mx mi diff off nz h₁ price
    subst i
    exact .inl ⟨h₁.swap,finalFee⟩
  exact .inr ⟨side,mx,price,nil⟩

end Boundary


#print axioms Boundary.tipAlternatives
end PortChart.Exit
