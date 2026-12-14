import PortChartContactCell
import BoardLibrary

/-! Retained-cut BR4 existence AND uniqueness use only cells at
equality of the dual inequalities and the cut masks on the word. -/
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


theorem Harvest.Contact.file (a : h.Contact sc u) (m : k∈h.board.old)
    (mi : h.ledger.sets k i=true) : (reserve h.board).p i=h.ledger.p i :=
  steady a.annotation a.capital (a.oldAxis m mi) (sharedSiteContact a m mi).2

theorem Harvest.Contact.frozenMask (a : h.Contact sc u) (m : k∈h.board.old)
    (mi : h.ledger.sets k i=true) (l : Nat) :
    (reserve h.board).sets l i=h.ledger.sets l i :=
  (maskAxis h.board l (sharedSiteContact a m mi).1).trans
    (h.ledger.oldZone (a:=h.front.desk) (a.phase.base.escrow.loc.scope _ (labelContact a m) _ mi) l)

theorem Harvest.Contact.frozenWire (a : h.Contact sc u) (p : Folios sc u h.front h.ledger routes)
    (both : Double h.front.desk.shelf h.ledger) (m : k∈h.board.old)
    (mi : h.ledger.sets k i=true) (mj : h.ledger.sets k j=true) :
    ((reserve h.board).wires (h.restarted u routes).desk).edge i j ↔
    (h.ledger.wires h.front.desk).edge i j := by
  let v := reserve h.board
  have eq : sep v.sets v.q v.cs i j = sep h.ledger.sets h.ledger.q h.ledger.cs i j :=
    (a.annotation.separation (sharedSiteContact a m mi).1 (sharedSiteContact a m mj).1).trans
      (h.ledger.zonesSep (a:=h.front.desk) (a.phase.base.escrow.loc.scope _ (labelContact a m) _ mi)
        (a.phase.base.escrow.loc.scope _ (labelContact a m) _ mj))
  change (Touch (post h routes).M i j ∧ sep v.sets v.q v.cs i j=v.p i+v.p j) ↔
    Touch h.front.desk.shelf.M i j ∧
    sep h.ledger.sets h.ledger.q h.ledger.cs i j=h.ledger.p i+h.ledger.p j
  unfold v
  rw [eq,a.file m mi,a.file m mj]
  apply and_congr_left
  intro tight
  have back : sep h.ledger.sets h.ledger.q h.ledger.cs j i=h.ledger.p j+h.ledger.p i := by
    rw [ParityTight.sep_symm,tight]
    grind
  rw [Touch,Touch,a.cell p both m mi mj tight,a.cell p both m mj mi back]

theorem Harvest.Contact.frozenMatch (a : h.Contact sc u) (p : Folios sc u h.front h.ledger routes)
    (both : Double h.front.desk.shelf h.ledger) (m : k∈h.board.old)
    (on : ∀ x∈L,h.ledger.sets k x=true) (f : Nat→Nat) :
    ParityBR.Match ((reserve h.board).wires (h.restarted u routes).desk)
      (ParityBRUnique.holes L i) f ↔
    ParityBR.Match (h.ledger.wires h.front.desk) (ParityBRUnique.holes L i) f := by
  have roster : (reserve h.board).cs.Perm h.ledger.cs := a.annotation.rosterOrder
  constructor
  · intro z
    refine ⟨z.maps,z.inv,z.non,fun x hx=>(a.frozenWire p both m (on _ hx.1)
      (on _ (z.maps x hx).1)).mp (z.edge x hx),?_⟩
    rintro _ ⟨l,ml,pos,rfl⟩ x y ⟨lx,cx,fx⟩ ⟨ly,cy,fy⟩
    apply z.tight _ ⟨l,roster.mem_iff.mpr ml,pos,rfl⟩ x y
    · refine ⟨lx,?_,?_⟩
      · rw [a.frozenMask m (on _ lx.1)];exact cx
      · change (reserve h.board).sets l (f x) ≠ true
        rw [a.frozenMask m (on _ (z.maps x lx).1)];exact fx
    refine ⟨ly,?_,?_⟩
    · rw [a.frozenMask m (on _ ly.1)];exact cy
    · change (reserve h.board).sets l (f y) ≠ true
      rw [a.frozenMask m (on _ (z.maps y ly).1)];exact fy
  intro z
  refine ⟨z.maps,z.inv,z.non,fun x hx=>(a.frozenWire p both m (on _ hx.1)
    (on _ (z.maps x hx).1)).mpr (z.edge x hx),?_⟩
  rintro _ ⟨l,ml,pos,rfl⟩ x y ⟨lx,cx,fx⟩ ⟨ly,cy,fy⟩
  apply z.tight _ ⟨l,roster.mem_iff.mp ml,pos,rfl⟩ x y
  · refine ⟨lx,?_,?_⟩
    · rw [←a.frozenMask m (on _ lx.1)];exact cx
    · change h.ledger.sets l (f x) ≠ true
      rw [←a.frozenMask m (on _ (z.maps x lx).1)];exact fx
  refine ⟨ly,?_,?_⟩
  · rw [←a.frozenMask m (on _ ly.1)];exact cy
  · change h.ledger.sets l (f y) ≠ true
    rw [←a.frozenMask m (on _ (z.maps y ly).1)];exact fy

theorem Harvest.Contact.frozenOnly (a : h.Contact sc u) (p : Folios sc u h.front h.ledger routes)
    (both : Double h.front.desk.shelf h.ledger) (m : k∈h.board.old)
    (on : ∀ x∈L,h.ledger.sets k x=true)
    (one : ParityBR.Unique (h.ledger.wires h.front.desk) (ParityBRUnique.holes L i)) :
    ParityBR.Unique ((reserve h.board).wires (h.restarted u routes).desk)
      (ParityBRUnique.holes L i) := by
  obtain ⟨f,mf,un⟩:=one
  exact ⟨f,(a.frozenMatch p both m on f).mpr mf,fun g mg=>un g ((a.frozenMatch p both m on g).mp mg)⟩

#print axioms Harvest.Contact.file
#print axioms Harvest.Contact.frozenMask
#print axioms Harvest.Contact.frozenWire
#print axioms Harvest.Contact.frozenMatch
#print axioms Harvest.Contact.frozenOnly
end PortChart.Exit
