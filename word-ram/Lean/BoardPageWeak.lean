import BoardPageActive
import BoardVolumeTarget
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

def WeakTargets (h : Harvest F P) (u : Input F P) (routes : Nat→List Nat) :=
  ∀ k∈h.board.new, ∀ i∈nextRoutes h routes k,
    Slice.Witness u (h.restarted u routes) (reserve h.board) k i

theorem PageTargets.weaken (pages : h.PageTargets u routes) : h.WeakTargets u routes := by
  intro k mk i mi
  obtain ⟨L,mem,p,_,m,q,_⟩ := pages k mk i mi
  exact ⟨L,mem,p,m,q⟩

def Indexed (h : Harvest F P) (u : Input F P) (routes : Nat→List Nat)
    (_ : Reopen.Gauge.Tray F) (k : Nat) :=
  ∀ i∈nextRoutes h routes k, Slice.HasPage u (h.restarted u routes) (reserve h.board) k i

theorem Contact.pages (a : h.Contact sc u) (busy : h.Busy u)
    (p : Folios sc u h.front h.ledger routes) (both : Double h.front.desk.shelf h.ledger)
    (lib : Library u h.front h.ledger routes storage)
    (fresh : h.WeakTargets u routes) : h.PageTargets u routes := by
  let s := h.restarted u routes
  let w := reserve h.board
  have start := a.restart busy p
  have v := start.tour.vault
  have cab : Cabinet s w := ⟨v.top,v.secure⟩
  have rule : Rule sc u w (selector h) (rack h.board) (h.Indexed u routes) := by
    intro g k ks reach v₀ mk below i mi
    rcases List.mem_append.mp (List.mem_reverse.mp mk) with old|new
    · exact Slice.tracked (a.stored busy p both lib old mi)
    obtain ⟨r,choice,pvt,_⟩ := touchesContact a busy new reach
    have spec : ∀x,x∈nextRoutes h routes k ↔ Eligible s.desk.shelf w (nextRoutes h routes) k r x := by
      intro x
      rw [generatedContact a routes reach choice]
      exact ⟨fun e=>⟨v.scope _ mk _ e.2.1,e.2⟩,fun e=>⟨v₀.scope _ mk _ e.2.1,e.2⟩⟩
    exact Slice.active start.present.base mk cab start.both start.present.even start.present.free
      pvt v.strict start.folios.stored (fun j c=>below j c.key c.ne c.below)
      spec mi (fresh _ new _ mi)
  have all := certify a.vault (R:=h.Indexed u routes) (fun _ p=>p) rule
  intro k mk
  exact all k (List.mem_reverse.mpr (List.mem_append_right _ mk))

theorem Contact.weakReload (a : h.Contact sc u) (busy : h.Busy u)
    (p : Folios sc u h.front h.ledger routes) (both : Double h.front.desk.shelf h.ledger)
    (lib : Library u h.front h.ledger routes storage) :
    Library u (h.restarted u routes) (reserve h.board) (nextRoutes h routes)
      (h.reload sc u storage) ↔ h.WeakTargets u routes :=
  (a.reloaded busy p both lib).trans ⟨PageTargets.weaken,a.pages busy p both lib⟩

end Harvest

#print axioms Harvest.Contact.weakReload
end PortChart.Exit
