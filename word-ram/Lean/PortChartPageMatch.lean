import PortChartPageStable
import ParityProgressEdit

/-! Nonsingularity plus equality in the restricted dual force each
perfect matching on this support to consist of tight edges and to
cross each positive cut at most once. -/
namespace PortChart.Exit.Page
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
open ParityBRUnique (holes)
open ParityBR (Unique)
open ParityLayout ParityBridge PortPivot
variable {V₀ V₁ X Y : List Nat} {z v : Nat}

open ParityShieldTerm (floorCost)
open ParityTight (ends_iff enumerate sep_symm crossing_few)
open ParityBR (Match)

theorem matched (base : Station sc u s w)
    (reg : ParityConnectJoin.Regular s.desk.shelf.M X Y)
    (paid : price w.p (X++Y)=floorCost w.sets w.q w.cs (X++Y)) :
    ∃ m, Match (w.wires s.desk) (fun i=>i∈X++Y) m := by
  obtain ⟨m,pair⟩ := ParityNonzero.from_minor reg.nd (ParityConnectJoin.minor_ne reg)
  have ordinary := ParityNonzero.as_match reg.nd pair
  obtain ⟨es,ep,ag⟩ := ParityTight.enumerate reg.nd ordinary
  have live : ∀x∈X++Y,Touch s.desk.shelf.M x (m x) := by
    intro x mx
    rcases ordinary.edge x mx with q|q
    · exact .inl q.2.2
    exact .inr q.2.2
  have cell : ∀e∈es,Touch s.desk.shelf.M e.1 e.2 := by
    intro e me
    rw [←(ag e me).1]
    exact live e.1 (ep.subset (ends_iff.mpr ⟨e,me,.inl rfl⟩))
  let dual := base.escrow.support
  obtain ⟨tight,cap⟩ := ParityShieldTerm.saturated base.escrow.ledger.nonneg paid ep
    (fun _ me=>dual.feasible _ _ (cell _ me))
  refine ⟨m,ordinary.maps,ordinary.inv,ordinary.non,?_,?_⟩
  · intro x mx
    refine ⟨live x mx,?_⟩
    obtain ⟨e,me,eq⟩ := ends_iff.mp (ep.symm.subset mx)
    have fee := tight e me
    change sep w.sets w.q w.cs x (m x)=w.p x+w.p (m x)
    rcases eq with rfl|rfl
    · rw [(ag e me).1,fee]
    rw [(ag e me).2,sep_symm,fee,AddCommMonoid.add_comm]
  rintro _ ⟨j,mj,pos,rfl⟩
  exact (crossing_few _ reg.nd ep ag).mp (cap j mj pos)

theorem Sheet.balance (d : Sheet h k X Y) (a : h.Contact sc u) :
    let w := reserve h.board
    ParityBud.price w.p (X++Y) = floorCost w.sets w.q w.cs (X++Y) := by
  change ParityBud.price h.board.signed (X++Y)=floorCost (mask h.board) h.board.p (roster h.board) (X++Y)
  rw [d.price,ParityProgressEdit.floor_perm _ _ a.annotation.rosterOrder]
  generalize h.board.cs=keys
  induction keys with
  | nil => rfl
  | cons j js ih =>
    rw [floorCost,floorCost,ih,Spine.popEq (fun _ m=>maskAxis h.board j (d.axes m))]

theorem Sheet.matching (d : Sheet h k X Y) (start : h.Restart sc u routes)
    (mk : k∈h.board.new) :
    ∃ m, Match ((reserve h.board).wires (h.restarted u routes).desk) (fun i=>i∈X++Y) m :=
  matched start.present.base (d.saved start.contact mk routes) (d.balance start.contact)

#print axioms matched
#print axioms Sheet.balance
#print axioms Sheet.matching
end PortChart.Exit.Page
