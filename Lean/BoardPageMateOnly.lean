import BoardPageMate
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
variable {r : Nat}

theorem Slice.contactOnly (base : Station sc u s w) (mk : k∈w.cs)
    (p : Folios sc u s w routes) (cab : Cabinet s w) (paid : w.paidAll)
    (even : u.m%2=0) (free : Free u s.desk s.mark)
    (c : Child w j k) (d : Child w l k) (ne : j≠l)
    (xi : w.sets j x=true) (yi : w.sets l y=true)
    (xy : (w.wires s.desk).edge x y) (on : w.sets k r=true) (off : w.sets j r=false)
    (xz : (w.wires s.desk).edge x r) : r=y := by
  obtain ⟨disc,a⟩ := Slice.scene base mk p cab paid even free
  exact a.only c d ne xi yi xy on off xz

namespace Harvest.Contact
variable (a : h.Contact sc u) (p : Folios sc u h.front h.ledger routes)
    (mk : k∈h.ledger.cs)
    (c : Child h.ledger j k) (d : Child h.ledger l k) (ne : j≠l)
    (xi : h.ledger.sets j x=true) (yi : h.ledger.sets l y=true)
    (xy : (h.ledger.wires h.front.desk).edge x y)

include a p mk c d ne xi yi xy
theorem contactOnly (on : h.ledger.sets k r=true) (off : h.ledger.sets j r=false)
    (xz : (h.ledger.wires h.front.desk).edge x r) : r=y :=
  Slice.contactOnly a.phase.base mk p ⟨a.cards.shape,a.cards.secure⟩ a.paid a.phase.even
    a.phase.free c d ne xi yi xy on off xz

theorem forcedMate (cross : h.crossSite l y) :
    h.ledger.sets k (h.board.matching y)=false ∨ h.board.matching y=x := by
  cases yes : h.ledger.sets k (h.board.matching y) with
  | false => exact .inl rfl
  | true =>
    exact .inr (a.contactOnly p mk d c ne.symm yi xi (Slice.reverseEdge xy)
      yes cross.2.2 (a.oldMatch.edge _ cross.1))

end Harvest.Contact
#print axioms Slice.contactOnly
#print axioms Harvest.Contact.contactOnly


#print axioms Harvest.Contact.forcedMate
end PortChart.Exit
