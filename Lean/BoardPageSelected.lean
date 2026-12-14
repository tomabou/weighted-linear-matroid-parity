import BoardPageCostRecover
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



open Slice.Zone OldCross

def Compensates (h : Harvest F P) (k : Nat) :=
  ∃ i∈h.sites, IsBud h.ledger k i ∧
    (IsBud h.ledger k (h.board.matching i) ∨ h.ledger.sets k (h.board.matching i)=false)

include a busy p both prior mk c no
theorem selectedBalance (xSelected:x∈h.sites) (xOn:h.ledger.sets k x=true)
    (yOn:h.ledger.sets k (h.board.matching x)=true)
    (ext:Slice.OpenEdge h.ledger k x (h.board.matching x))
    (highX:High h.ledger k x) (highY:High h.ledger k (h.board.matching x)) :
    Compensates h k := by
  obtain ⟨d,Z⟩ := a.originalZone p both prior mk
  let t:=toll h.ledger k
  let Q:=sep h.ledger.sets (tilt h.ledger k) h.ledger.cs
  have pays : cost Q (edges h)=price t (ends (edges h)) := by
    rw [price_perm _ (edgeUseContact a).1]
    exact (a.census _).trans (a.sitesToll Z).symm
  obtain ⟨e,m₀,side⟩:=ParityTight.ends_iff.mp ((edgeUseContact a).1.mem_iff.mpr xSelected)
  obtain ⟨_,_,fwd,bwd⟩ := edgeEndsContact a m₀
  have pos := Z.strictly xOn yOn ext highX highY
  have strict : t e.1+t e.2<Q e.1 e.2 := by
    rcases side with left|right
    · rw [left,fwd] at pos
      exact pos
    rw [right,bwd,Int.add_comm,ParityTight.sep_symm] at pos
    exact pos
  obtain ⟨f,mf,gap⟩ := reimbursed Q t _ pays e m₀ strict
  obtain ⟨fi,fj,fx,fy⟩:=edgeEndsContact a mf
  rcases Z.deficit gap (a.coverBefore busy p both prior mk c no) with ⟨b,z⟩|⟨b,z⟩
  · exact ⟨f.1,fi,b,by rw [fx]; exact z⟩
  exact ⟨f.2,fj,b,by rw [fy]; exact z⟩

theorem selectedBridge (xSelected:x∈h.sites) (d : Child h.ledger l k)
    (e : Child h.ledger m k) (ne : l≠m)
    (xi : h.ledger.sets l x=true) (yi : h.ledger.sets m (h.board.matching x)=true) :
    Compensates h k := by
  refine a.selectedBalance busy p both prior mk c no xSelected (d.below _ xi) (e.below _ yi) ?_
    (.inr ⟨l,d,xi⟩) (.inr ⟨m,e,yi⟩)
  intro n sub on
  have eq := d.unique a.cards.shape.lam sub xi on
  subst n
  exact Bool.eq_false_iff.mpr (fun q=>ne (d.unique a.cards.shape.lam e q yi))

theorem selectedTip (xSelected:tip h.ledger k∈h.sites) (e : Child h.ledger m k)
    (yi : h.ledger.sets m (h.board.matching (tip h.ledger k))=true) :
    Compensates h k := by
  obtain ⟨d,Z⟩ := a.originalZone p both prior mk
  refine a.selectedBalance busy p both prior mk c no xSelected (Z.docket.both Z.slot).1
    (e.below _ yi) ?_ (.inl rfl) (.inr ⟨m,e,yi⟩)
  exact fun n sub on=>False.elim (Z.tipZero ⟨n,sub,on⟩)
end Harvest.Contact

#print axioms Harvest.Contact.selectedBalance
end PortChart.Exit
