import BoardPageInherited
import BoardPageWeak
import PortChartPageTransfer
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
open ForestLine (mate)
open Slice (HasPage RealPages RealPaths ChildPaths)

def RealBank (u : Input F P) (s : Frontline F P) (w : Books P) :=
  ∀ k∈w.cs, RealPages u s w k

structure Archive (u : Input F P) (s : Frontline F P) (w : Books P)
    (routes : Nat→List Nat) (storage : Nat→Nat→List Nat) : Prop where
  main : Library u s w routes storage
  real : RealBank u s w


theorem Harvest.Contact.keptPage (a : h.Contact sc u) (busy : h.Busy u)
    (p : Folios sc u h.front h.ledger routes) (both : Double h.front.desk.shelf h.ledger)
    (m : k∈h.board.old) (page : HasPage u h.front h.ledger k i) :
    HasPage u (h.restarted u routes) (reserve h.board) k i := by
  obtain ⟨L,mi,x,occ,mat⟩ := page
  have vol := x.volume a.phase.base (labelContact a m) mi mat
  have budEq : (reserve h.board).stalk k=h.ledger.stalk k := sameBudContact a m
  have net := (a.restart busy p).present.base.escrow.toNetwork
  have all : ∀ x∈L,(reserve h.board).sets k x=true := fun y my=>
    (a.frozenMask m (x.inner y my) k).trans (x.inner y my)
  refine Slice.tracked (L:=L) ?_
  unfold Slice.At
  rw [budEq]
  refine ⟨⟨vol.here,vol.nd,?_,?_,vol.real,a.oldSaved m vol x.inner,
    a.frozenOnly p both m x.inner vol.only⟩,a.oldOccupied m occ x.inner,all⟩
  · intro y my
    exact net.loc.scope _ (a.resident m) _ (all _ my)
  intro y my
  exact net.loc.block _ (a.resident m) _ _ (all y my) (all i mi)

theorem Harvest.Contact.mateZone (a : h.Contact sc u)
    (m : k∈h.board.cs) (mi : i∈ends (graph u)) :
    h.ledger.sets k (mate i)=h.ledger.sets k i := by
  obtain ⟨e,me,side⟩ := ParityTight.ends_iff.mp mi
  obtain ⟨f,g,_⟩ := Page.adjacent a.phase.even me
  have eq := a.phase.base.escrow.real _ m _ me
  rcases side with rfl|rfl
  · rw [f,eq]
  rw [g,eq]

theorem Harvest.Restart.transferReal (start : h.Restart sc u routes)
    (old : RealBank u h.front h.ledger) (mk : k∈h.board.new) :
    RealPaths u (h.restarted u routes) (reserve h.board) k := by
  intro i mi on
  have a := start.contact
  have key := a.annotation.all.subset (List.mem_append_right _ mk)
  have inn := (linesContact a key mi).symm.trans on
  apply Page.transfer start mk mi inn
  split
  · exact old k key _ (Page.mateFacts a.phase.even mi).1 ((a.mateZone key mi).trans inn)
  exact old k key _ mi inn

#print axioms Harvest.Restart.transferReal
end PortChart.Exit
