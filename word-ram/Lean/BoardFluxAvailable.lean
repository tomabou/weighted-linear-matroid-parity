import BoardFluxSource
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

def Available (u:Input F P) (s:Frontline F P) (w:Books P) (k:Nat) :=
  ∀i l,Child w i k→Child w l k→i≠l→
    HasPage u s w k (w.stalk i) ∨ HasPage u s w k (w.stalk l)

theorem sourceHH (a : h.Contact sc u) (busy : h.Busy u)
    (p : Folios sc u h.front h.ledger routes) (both : Double h.front.desk.shelf h.ledger)
    (prior : Archive u h.front h.ledger routes storage) (mk : k∈h.board.new)
    (c : Child (reserve h.board) j k) (no:¬Slice.Lead (h.restarted u routes) (W) k j)
    (adm:(W).stalk j∈nextRoutes h routes k)
    (eligible:Available u h.front h.ledger k) : HH h.ledger h.front k := by
  obtain ⟨disc,Z⟩:=a.originalZone p both prior mk
  have all:=a.coverBefore busy p both prior mk c no
  obtain ⟨l,d,ne,_⟩:=a.donorSibling busy p both prior mk c no adm
  have kc:=(a.visitedFee mk).1
  have f:=(childrenContact a kc).mp d
  have e:=(childrenContact a kc).mp c
  exact (eligible _ _ f e ne).elim
    (fun v=>deficitSource Z f all v.witness)
    (fun v=>deficitSource Z e all v.witness)

end Boundary


#print axioms Boundary.sourceHH
end PortChart.Exit
