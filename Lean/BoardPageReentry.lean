import BoardPageRecur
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



namespace Harvest

/-- Required geometric contacts, limited to child buds actually retained by
the new orientation of a touched key. No path or matching choices remain. -/
def Leads (h : Harvest F P) (u : Input F P) (routes : Nat→List Nat) : Prop :=
  ∀ k∈h.board.new, ∀j,Child (reserve h.board) j k →
    (reserve h.board).stalk j∈nextRoutes h routes k →
    Slice.Lead (h.restarted u routes) (reserve h.board) k j

theorem Contact.budsByLeads (a : h.Contact sc u) (busy : h.Busy u)
    (p : Folios sc u h.front h.ledger routes) (both : Double h.front.desk.shelf h.ledger)
    (prior : Archive u h.front h.ledger routes storage) (leads : h.Leads u routes) :
    h.BudTargets u routes := by
  let s := h.restarted u routes
  let w := reserve h.board
  let rs := nextRoutes h routes
  have start := a.restart busy p
  have v := start.tour.vault
  have cab : Cabinet s w := ⟨v.top,v.secure⟩
  let R (g : Tray F) (k : Nat) := Settled sc u g w rs k ∧ h.Indexed u routes g k
  have stable : Stable w R := fun kept done=>⟨kept.settled done.1,done.2⟩
  have rule : Rule sc u w (selector h) (rack h.board) R := by
    intro g k ks reach v₀ mk below
    refine ⟨Heritage.ruleContact a busy p.stored start.words g k ks reach v₀ mk
      (fun j m e n=>(below j m e n).1),?_⟩
    rcases List.mem_append.mp (List.mem_reverse.mp mk) with old|new
    · intro i mi
      exact Slice.tracked (a.stored busy p both prior.main old mi)
    obtain ⟨r,choice,pvt,_⟩ := touchesContact a busy new reach
    have spec : ∀x,x∈rs k ↔ Eligible s.desk.shelf w rs k r x := by
      intro x
      rw [show rs k=nextRoutes h routes k from rfl,generatedContact a routes reach choice]
      exact ⟨fun e=>⟨v.scope _ mk _ e.2.1,e.2⟩,fun e=>⟨v₀.scope _ mk _ e.2.1,e.2⟩⟩
    have kid : ∀j,Child w j k→∀x∈rs j, Slice.HasPage u s w j x :=
      fun j c=>(below j c.key c.ne c.below).2
    have real := start.transferReal prior.real new
    obtain ⟨disc,position⟩ := start.folios.indexed _ mk
    have raw := Reopen.Gauge.removed (routes:=rs) v₀ pvt
      (fun j c=>(below j c.key c.ne c.below).1)
    have quiet : Reopen.Gauge.Quiet u s.desk.shelf.B w k := by
      change Reopen.Gauge.Quiet u (post h routes).B w k
      rw [start.exactB]
      exact quietAfterContact a (a.visitedFee new).1
    have rotor : Slice.Rotor sc u s w rs k r disc :=
      ⟨start.present.base,v,start.present.even,start.present.free,start.both,start.folios.stored,
       position.fact,quiet,mk,(Docket.vault v₀).full pvt,⟨v.scope _ mk _ raw.2.1,raw.2⟩,spec⟩
    have children := rotor.supply kid real (leads k new)
    intro i mi
    have path := Slice.place start.present.base mk cab v.strict start.folios.stored kid
      ((spec _).mp mi) mi real children
    exact Slice.active start.present.base mk cab start.both start.present.even start.present.free
      pvt v.strict start.folios.stored kid spec mi path
  have all := certify a.vault stable rule
  intro k mk j _ mi
  exact ((all k (List.mem_reverse.mpr (List.mem_append_right _ mk))).2 _ mi).witness

theorem Contact.leadExact (a : h.Contact sc u) (busy : h.Busy u)
    (p : Folios sc u h.front h.ledger routes) (both : Double h.front.desk.shelf h.ledger)
    (prior : Archive u h.front h.ledger routes storage) :
    Archive u (h.restarted u routes) (reserve h.board) (nextRoutes h routes)
      (h.reload sc u storage) ↔ h.Leads u routes := by
  apply (a.archiveExact busy p both prior).trans
  refine ⟨?_,a.budsByLeads busy p both prior⟩
  intro paths k mk j c mi
  have start := a.restart busy p
  have v := start.tour.vault
  exact Slice.budLead start.present.base (List.mem_reverse.mpr (List.mem_append_right _ mk))
    ⟨v.top,v.secure⟩ c (paths _ mk _ c mi)

end Harvest


#print axioms Harvest.Contact.leadExact
end PortChart.Exit
