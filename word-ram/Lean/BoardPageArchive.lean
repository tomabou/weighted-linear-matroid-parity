import BoardPageReal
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


namespace Harvest

def BudTargets (h : Harvest F P) (u : Input F P) (routes : Nat→List Nat) :=
  ∀ k∈h.board.new, ChildPaths u (h.restarted u routes) (reserve h.board) (nextRoutes h routes) k

def LibraryAndReal (h : Harvest F P) (u : Input F P) (routes : Nat→List Nat)
    (g : Tray F) (k : Nat) :=
  h.Indexed u routes g k ∧ RealPages u (h.restarted u routes) (reserve h.board) k

theorem Contact.archive (a : h.Contact sc u) (busy : h.Busy u)
    (p : Folios sc u h.front h.ledger routes) (both : Double h.front.desk.shelf h.ledger)
    (prior : Archive u h.front h.ledger routes storage) (buds : h.BudTargets u routes) :
    Archive u (h.restarted u routes) (reserve h.board) (nextRoutes h routes)
      (h.reload sc u storage) := by
  let s := h.restarted u routes
  let w := reserve h.board
  let rs := nextRoutes h routes
  have start := a.restart busy p
  have v := start.tour.vault
  have cab : Cabinet s w := ⟨v.top,v.secure⟩
  have rule : Rule sc u w (selector h) (rack h.board) (h.LibraryAndReal u routes) := by
    intro g k ks reach v₀ mk below
    rcases List.mem_append.mp (List.mem_reverse.mp mk) with old|new
    · constructor
      · intro i mi
        exact Slice.tracked (a.stored busy p both prior.main old mi)
      intro i mi on
      have key := labelContact a old
      exact a.keptPage busy p both old
        (prior.real k key _ mi ((linesContact a key mi).symm.trans on))
    obtain ⟨r,choice,pvt,_⟩ := touchesContact a busy new reach
    have spec : ∀x,x∈rs k ↔ Eligible s.desk.shelf w rs k r x := by
      intro x
      rw [show rs k=nextRoutes h routes k from rfl,generatedContact a routes reach choice]
      exact ⟨fun e=>⟨v.scope _ mk _ e.2.1,e.2⟩,fun e=>⟨v₀.scope _ mk _ e.2.1,e.2⟩⟩
    have kid : ∀j,Child w j k→∀x∈rs j, HasPage u s w j x :=
      fun j c=>(below j c.key c.ne c.below).1
    have real := start.transferReal prior.real new
    constructor
    · intro i mi
      have route := Slice.place start.present.base mk cab v.strict start.folios.stored kid
        ((spec _).mp mi) mi real (buds _ new)
      exact Slice.active start.present.base mk cab start.both start.present.even start.present.free
        pvt v.strict start.folios.stored kid spec mi route
    intro i mi on
    exact Slice.fromMatch start.present.base mk cab start.both start.present.even start.present.free
      pvt (fun x=>(spec x).mpr) v.strict start.folios.stored kid
      (fun j c yes=>(below j c.key c.ne c.below).2 _ mi yes)
      (Slice.untippedReal start.present.base mi) (real i mi on)
  have all := certify a.vault (R:=h.LibraryAndReal u routes) (fun _ p=>p) rule
  exact ⟨(a.reloaded busy p both prior.main).mpr (fun k mk=>
    (all k (List.mem_reverse.mpr (List.mem_append_right _ mk))).1),
    fun k mk=>(all k mk).2⟩

theorem Contact.archiveExact (a : h.Contact sc u) (busy : h.Busy u)
    (p : Folios sc u h.front h.ledger routes) (both : Double h.front.desk.shelf h.ledger)
    (prior : Archive u h.front h.ledger routes storage) :
    Archive u (h.restarted u routes) (reserve h.board) (nextRoutes h routes)
      (h.reload sc u storage) ↔ h.BudTargets u routes := by
  refine ⟨?_,a.archive busy p both prior⟩
  intro now k mk j _ hit
  exact (necessary now.main).weaken _ mk _ hit

end Harvest

#print axioms Harvest.Contact.archiveExact
end PortChart.Exit
