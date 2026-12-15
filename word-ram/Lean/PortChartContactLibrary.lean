import PortChartContactFrozen

/-! Every untouched word survives on exactly its old index list.
This includes dormant nonmaximal units: the new enclosing hierarchy
must preserve all their mask incidences, not merely their own cut. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ParityShieldRound ParityShieldCarry ForestLine.Executable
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


theorem Harvest.Contact.resident (a : h.Contact sc u) (m : k∈h.board.old) :
    k∈(reserve h.board).cs := a.annotation.rosterOrder.mem_iff.mpr (labelContact a m)

theorem Harvest.Contact.giant (a : h.Contact sc u) (n : l∈h.board.new)
    (x : Nat) (live : x∈h.front.desk.shelf.axes) :
    ((reserve h.board).link l).1 ≠ x ∧ ((reserve h.board).link l).2 ≠ x := by
  have hit := a.phase.base.escrow.toNetwork.visited n
  have b : x<h.front.desk.vacant := Desk.spareGt live
  have left : (h.board.gate l).row=2*h.front.desk.vacant+2*l := hit.1
  have right : (h.board.gate l).col=2*h.front.desk.vacant+2*l+1 := hit.2
  change (twin h.board l).1 ≠ x ∧ (twin h.board l).2 ≠ x
  rcases choice h.board l with e|e <;> rw [e] <;> simp only [left,right] <;> omega

theorem Harvest.Contact.wrapped (a : h.Contact sc u) (m : k∈h.board.old)
    (n : l∈h.board.new) (mx : h.ledger.sets k x=true)
    (on : (reserve h.board).sets l x=true) :
    (reserve h.board).sets l (h.ledger.stalk k)=true := by
  let v := reserve h.board
  have old := a.resident m
  have new : l∈v.cs := List.mem_reverse.mpr (List.mem_append_right _ n)
  have ordered : (h.board.old++h.board.new).Pairwise (fun i j=>¬Below v.sets j i) := by
    have o := a.vault.top.order
    change (h.board.old++h.board.new).reverse.reverse.Pairwise _ at o
    rw [List.reverse_reverse] at o
    exact o
  have bad := (List.pairwise_append.mp ordered).2.2 _ m _ n
  change v.sets l (bud h.ledger k)=true
  rw [←sameBudContact a m]
  apply (ancestors a.vault old new).mpr
  refine ⟨fun e=>notNewContact a m (e.symm ▸ n),?_⟩
  rcases a.vault.top.lam _ old _ new with sub|sub|apart
  · exact sub
  · exact False.elim (bad sub)
  have ox : v.sets k x=true := (a.frozenMask m mx k).trans mx
  exact False.elim (Bool.false_ne_true ((apart x ox).symm.trans on))

theorem Harvest.Contact.oldSaved (a : h.Contact sc u) (m : k∈h.board.old)
    (vol : Volume u h.front.desk h.ledger i (h.ledger.stalk k) L)
    (on : ∀x∈L,h.ledger.sets k x=true) :
    let v := reserve h.board
    let b := h.ledger.stalk k
    ∀ l∈v.cs, ((v.link l).1∈b::L ↔ (v.link l).2∈b::L) ∧
      ∀ j∈b::L,v.sets l b=false → v.sets l j=true → (v.link l).1∈b::L := by
  intro v b l ml
  rcases List.mem_append.mp (List.mem_reverse.mp ml) with old|new
  · unfold v
    rw [fixedContact a old,sameMaskContact a old]
    exact vol.saved l (labelContact a old)
  have live : ∀ x∈b::L,x∈h.front.desk.shelf.axes := by
    intro x mx
    rcases List.mem_cons.mp mx with rfl|hi
    · exact (a.phase.base.escrow.toNetwork.stalk (labelContact a m)).1
    exact vol.axis hi
  refine ⟨⟨fun e=>False.elim ((a.giant new _ (live _ e)).1 rfl),
    fun e=>False.elim ((a.giant new _ (live _ e)).2 rfl)⟩,?_⟩
  intro j mj off yes
  rcases List.mem_cons.mp mj with rfl|hi
  · exact False.elim (Bool.false_ne_true (off.symm.trans yes))
  exact False.elim (Bool.false_ne_true (off.symm.trans (a.wrapped m new (on _ hi) yes)))

theorem Harvest.Contact.oldOccupied (a : h.Contact sc u) (m : k∈h.board.old)
    (occ : Occupies u h.ledger (h.ledger.stalk k::L))
    (on : ∀x∈L,h.ledger.sets k x=true) :
    Occupies u (reserve h.board) (h.ledger.stalk k::L) := by
  have same : ∀ x∈h.ledger.stalk k::L,∀ l,(reserve h.board).sets l x=h.ledger.sets l x := by
    intro y my l
    rcases List.mem_cons.mp my with rfl|hy
    · have axis := budAxisContact a (labelContact a m)
      rw [sameBudContact a m] at axis
      exact (maskAxis h.board l axis).trans (h.ledger.oldZone (a:=h.front.desk)
        (a.phase.base.escrow.toNetwork.stalk (labelContact a m)).1 l)
    exact a.frozenMask m (on y hy) l
  intro x mx
  obtain ⟨y,my,real,sub⟩:=occ x mx
  refine ⟨y,my,real,?_⟩
  intro l ml
  rw [same x mx,same y my]
  exact sub l (a.annotation.rosterOrder.subset ml)

theorem Harvest.Contact.stored (a : h.Contact sc u) (busy : h.Busy u)
    (p : Folios sc u h.front h.ledger routes) (both : Double h.front.desk.shelf h.ledger)
    (lib : Library u h.front h.ledger routes storage)
    (m : k∈h.board.old) (mi : i∈nextRoutes h routes k) :
    let s := h.restarted u routes
    let w := reserve h.board
    let L := storage k i
    Volume u s.desk w i (w.stalk k) L ∧ Occupies u w (w.stalk k :: L) ∧ ∀ x∈L,w.sets k x=true := by
  rw [oldRoutesContact a routes m] at mi
  obtain ⟨vol,occ,on⟩ := lib.stored k (labelContact a m) i mi
  have budEq : (reserve h.board).stalk k=h.ledger.stalk k := sameBudContact a m
  have net := (a.restart busy p).present.base.escrow.toNetwork
  have all : ∀ x∈storage k i,(reserve h.board).sets k x=true := fun x mx=>
    (a.frozenMask m (on x mx) k).trans (on x mx)
  dsimp only
  rw [budEq]
  refine ⟨⟨vol.here,vol.nd,?_,?_,vol.real,a.oldSaved m vol on,
    a.frozenOnly p both m on vol.only⟩,a.oldOccupied m occ on,all⟩
  · intro x mx
    exact net.loc.scope _ (a.resident m) _ (all x mx)
  intro x mx
  exact net.loc.block _ (a.resident m) _ _ (all x mx) (all i vol.here)

#print axioms Harvest.Contact.resident
#print axioms Harvest.Contact.giant
#print axioms Harvest.Contact.wrapped
#print axioms Harvest.Contact.oldSaved
#print axioms Harvest.Contact.oldOccupied
#print axioms Harvest.Contact.stored
end PortChart.Exit
