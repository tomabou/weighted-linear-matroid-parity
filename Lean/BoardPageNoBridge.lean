import BoardPageNoEdge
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

open PortPivot ParityLayout ParityBridge
namespace Harvest.Contact
local notation "B" => (reserve h.board)
local notation "A" => (h.restarted u routes)
variable (a : h.Contact sc u) (busy : h.Busy u)
  (p : Folios sc u h.front h.ledger routes) (both : Double h.front.desk.shelf h.ledger)
  (prior : Archive u h.front h.ledger routes storage)
  (mk : k∈h.board.new)
  (c : Child (reserve h.board) j k)
  (no : ¬ Slice.Lead (h.restarted u routes) (reserve h.board) k j)
  {disc : Disc} {m : Nat}




include a busy p both prior mk c no
theorem noBridge (d : Child (B) l k) (e : Child (B) m k) (ne : l≠m)
    (xi : (B).sets l x=true) (yi : (B).sets m y=true)
    (edge : ((B).wires (A).desk).edge x y) : False := by
  have start := a.restart busy p
  obtain ⟨disc,q⟩ := start.folios.indexed k (List.mem_reverse.mpr (List.mem_append_right _ mk))
  exact (a.zone busy p both prior mk q.fact).noBridge c no start.folios.stored d e ne xi yi edge

theorem noTip (d : Child (B) l k) (xi : (B).sets l x=true)
    (edge : ((B).wires (A).desk).edge x (tip (B) k)) : False := by
  have start := a.restart busy p
  obtain ⟨disc,q⟩ := start.folios.indexed k (List.mem_reverse.mpr (List.mem_append_right _ mk))
  exact (a.zone busy p both prior mk q.fact).noTip c no start.folios.stored d xi edge

#print axioms noBridge

end Harvest.Contact

#print axioms Harvest.Contact.noTip
end PortChart.Exit
