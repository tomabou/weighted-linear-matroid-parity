import BoardPageSight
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
  {disc : Disc}

include a busy p both prior
theorem realPaths (m : l∈(B).cs) :
    Slice.RealPaths u (A) (B) l := by
  rcases List.mem_append.mp (List.mem_reverse.mp m) with old|new
  · intro i mi on
    have key := labelContact a old
    exact (a.keptPage busy p both old
      (prior.real l key _ mi ((linesContact a key mi).symm.trans on))).witness
  exact (a.restart busy p).transferReal prior.real new

include mk
theorem zone (beam : Bearings sc u (A).desk.shelf.B (B) k disc) :
    Slice.Zone sc u (A) (B) k disc := by
  have start := a.restart busy p
  refine ⟨start.present.base,start.tour.vault,start.present.even,start.present.free,start.both,
    beam,?_,List.mem_reverse.mpr (List.mem_append_right _ mk),
    fun _ m=>a.realPaths busy p both prior m⟩
  change Reopen.Gauge.Quiet u (post h routes).B (B) k
  rw [start.exactB]
  exact quietAfterContact a (a.visitedFee mk).1

include c no
theorem noBare (real : x∈ends (graph u)) (on : (B).sets k x=true) :
    ∃l,Child (B) l k ∧ (B).sets l x=true := by
  obtain ⟨disc,q⟩ := (a.restart busy p).folios.indexed k
    (List.mem_reverse.mpr (List.mem_append_right _ mk))
  exact (a.zone busy p both prior mk q.fact).covered c no real on

theorem noSibling (beam : Bearings sc u (A).desk.shelf.B (B) k disc)
    (other : Child (B) l k) (ne : l≠j) :
    disc.wheel.Agree (Ground u (B) k) (2*j+1) (disc.wheel.side (2*l+1) true) (fun _=>0) :=
  (a.zone busy p both prior mk beam).sibling c no other ne

#print axioms noBare
end Harvest.Contact


#print axioms Harvest.Contact.noSibling
end PortChart.Exit
