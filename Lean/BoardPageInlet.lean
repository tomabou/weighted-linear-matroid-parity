import BoardPageNoBud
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




/-- One witness per touched parent suffices. No child to resolve is specified. -/
def Inlet (s : Frontline F P) (w : Books P) (u : Input F P) (k : Nat) : Prop :=
  (∃x∈ends (graph u),w.sets k x=true ∧ ∀l,Child w l k→w.sets l x=false) ∨
  (∃l,Child w l k ∧ ∃x,w.sets l x=true ∧ (w.wires s.desk).edge x (tip w k)) ∨
  (∃l m,Child w l k ∧ Child w m k ∧ l≠m ∧
    ∃x y,w.sets l x=true ∧ w.sets m y=true ∧ (w.wires s.desk).edge x y) ∨
  (∃l,Child w l k ∧ Slice.Witness u s w k (w.stalk l))

include a busy p both prior
include mk c no in
theorem noBud (d : Child (B) l k)
    (path : Slice.Witness u (A) (B) k ((B).stalk l)) : False := by
  obtain ⟨disc,q⟩ := (a.restart busy p).folios.indexed k
    (List.mem_reverse.mpr (List.mem_append_right _ mk))
  exact (a.zone busy p both prior mk q.fact).noBud c no d path

include mk c in
theorem viaInlet (source : Inlet (A) (B) u k) : Slice.Lead (A) (B) k j := by
  apply Classical.byContradiction
  intro no
  rcases source with ⟨x,real,on,abs⟩|⟨l,d,x,on,edge⟩|⟨l,m,d,e,ne,x,y,on,yes,edge⟩|⟨l,d,wit⟩
  · obtain ⟨l,d,xl⟩ := a.noBare busy p both prior mk c no real on
    exact Bool.false_ne_true ((abs l d).symm.trans xl)
  · exact a.noTip busy p both prior mk c no d on edge
  · exact a.noBridge busy p both prior mk c no d e ne on yes edge
  exact a.noBud busy p both prior mk c no d wit

theorem inletExact :
    Archive u (A) (B) (nextRoutes h routes) (h.reload sc u storage) ↔
      ∀ k∈h.board.new,(∃ j,Child (B) j k ∧ (B).stalk j∈nextRoutes h routes k) →
        Inlet (A) (B) u k := by
  constructor
  · intro post k mk ask
    obtain ⟨j,c,adm⟩ := ask
    exact .inr (.inr (.inr ⟨j,c,((a.archiveExact busy p both prior).mp post) _ mk _ c adm⟩))
  intro supply
  apply (a.leadExact busy p both prior).mpr
  intro k mk j c adm
  exact a.viaInlet busy p both prior mk c (supply k mk ⟨j,c,adm⟩)

end Harvest.Contact

#print axioms Harvest.Contact.inletExact
end PortChart.Exit
