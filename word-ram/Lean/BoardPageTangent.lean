import BoardPageTerminal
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




open Reopen.Gauge.Spine (Thread Panel)
open Slice.Zone (High IsBud InKid Binding Alternates)
variable {es : List (Nat×Nat)}
  (path : Thread (h.restarted u routes).desk.shelf (reserve h.board)
      (Spine.rows h.board) (Spine.cols h.board) es)
  (me : (x,y)∈es ∨ (y,x)∈es)
  (on : (reserve h.board).sets k x=true)

include a
theorem counterPanel (routes : Nat→List Nat) : Panel (h.restarted u routes).desk.shelf (B)
    (Spine.rows h.board) (Spine.cols h.board) (h.board.R++h.board.Z) := by
  change Panel (post h routes) (B) (Spine.rows h.board) (Spine.cols h.board) (h.board.R++h.board.Z)
  rw [postEq]
  exact (Spine.realizedContact a).walk a.vault (selector h) (B).cs.reverse

theorem counterThread (routes : Nat→List Nat) :
    ∃es,Thread (h.restarted u routes).desk.shelf (B) (Spine.rows h.board) (Spine.cols h.board) es := by
  have base : Vault sc u (h.restarted u routes).desk.shelf (B) := by
    change Vault sc u (post h routes) (B)
    rw [postEq]
    exact (tour a.vault (selector h) (B).cs.reverse).vault
  exact (a.counterPanel routes).thread base

include busy mk
theorem nontrivialPanel :
    price (B).p ((h.board.R++h.board.Z).filter ((B).sets k))≠0 := by
  change price h.board.signed ((h.board.R++h.board.Z).filter (mask h.board k))≠0
  have same := List.filter_congr (p:=mask h.board k) (q:=h.board.zones k)
    (l:=h.board.R++h.board.Z) (fun _ mi=>maskAxis h.board k (Spine.realAxisContact a mi))
  rw [same]
  exact a.visitedNonzero busy mk

include p both prior c no
theorem reverseSide (hit : ((B).wires (A).desk).edge x y) (inside : (B).sets k y=true)
    (on₀ : (B).sets k x=true) (ext : Slice.OpenEdge (B) k x y) : Alternates (B) k x y := by
  have start := a.restart busy p
  obtain ⟨disc,q⟩ := start.folios.indexed k (List.mem_reverse.mpr (List.mem_append_right _ mk))
  exact (a.zone busy p both prior mk q.fact).alternates c no on₀ start.folios.stored inside hit ext

include path me
theorem tangent : ((B).wires (A).desk).edge x y ∧ Binding (B) k x y := by
  have start := a.restart busy p
  obtain ⟨disc,q⟩ := start.folios.indexed k (List.mem_reverse.mpr (List.mem_append_right _ mk))
  exact (a.zone busy p both prior mk q.fact).activeEdge c no start.folios.stored
    (a.counterPanel routes) (fun _ m=>(a.selectedReal.mp m).1) path me

include on
theorem terminal (away : (B).sets k y=false) : InKid (B) k x := by
  have start := a.restart busy p
  obtain ⟨disc,q⟩ := start.folios.indexed k (List.mem_reverse.mpr (List.mem_append_right _ mk))
  exact (a.zone busy p both prior mk q.fact).terminal c no on start.folios.stored
    (a.counterPanel routes) (fun _ m=>(a.selectedReal.mp m).1)
    (a.nontrivialPanel busy mk) path me away

#print axioms counterThread
#print axioms tangent

end Harvest.Contact

#print axioms Harvest.Contact.terminal
end PortChart.Exit
