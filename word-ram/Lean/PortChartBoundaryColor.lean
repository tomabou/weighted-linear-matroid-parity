import PortChartBoundaryProjection
namespace PortChart.Exit.Boundary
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

open ParityBridge ParityInsertAug ParityNonzero ParityConnectPivot
  PortChart.Boundary ParityBud
open ParityPivotDual (col)
variable {b : Proposal F (Lex P)} {G : ParityBR.Graph Nat}
  {v n : Nat→Lex P} {A M : Nat→Nat→F} {e r t : Nat}

variable {side : Bool} {o d : Option Nat} {z g : Nat}


open ParityShieldPort (depth)
open PortPivot
variable (a : h.Contact sc u) (pkt : Packet h.board M v)
  (zero : Zero h.board v) (mk : k∈h.board.new)
local notation "B" => h.board
local notation "W" => h.ledger
local notation "D₀" => bud h.ledger k
local notation "T₀" => tip h.ledger k
local notation "dep" => depth h.board.zones h.board.p h.board.cs


theorem commonColor (d : Docket w) (m : k∈w.cs) (child : Child w j k)
    (n : l∈w.cs) : w.sets l (bud w j)=w.sets l (tip w k) := by
  have inB : w.sets k (bud w j)=true := by
    have eq : w.sets k (bud w j)=w.sets k (tip w j) :=
      Classical.byContradiction (fun e=>child.ne (((d.door child.key m).mp e).symm))
    exact eq.trans (child.below _ (d.both child.key).1)
  by_cases yes : w.sets l (tip w k)=true
  · exact (d.below m n yes _ inB).trans yes.symm
  have no : w.sets l (bud w j)=false := by
    apply Bool.eq_false_iff.mpr
    intro touch
    have diff : l≠j := by
      rintro rfl
      exact Bool.false_ne_true ((d.both n).2.1.symm.trans touch)
    have eq : w.sets l (bud w j)=w.sets l (tip w j) :=
      Classical.byContradiction (fun e=>diff ((d.door child.key n).mp e))
    have low:=d.below child.key n (eq.symm.trans touch)
    rcases d.shape.lam _ m _ n with u₀|u₀|u₀
    · exact yes (u₀ _ (d.both m).1)
    · have same := (child.direct _ n low u₀).resolve_left diff
      subst l
      exact yes (d.both m).1
    exact Bool.false_ne_true ((u₀ _ inB).symm.trans touch)
  exact no.trans (Bool.eq_false_iff.mpr yes).symm

include a mk
theorem color (child : Child (W) j k) (n : l∈(B).cs) :
    (B).zones l (bud (W) j)=(B).zones l (T₀) := by
  have ax := (a.phase.base.escrow.toNetwork.stalk child.key).1
  exact ((W).oldZone (a:=h.front.desk) ax _).trans
    ((commonColor (Docket.originalContact a) (a.visitedFee mk).1 child n).trans
      ((W).oldZone (a:=h.front.desk) (a.onShelf (a.newTip mk)) _).symm)

theorem central (child : Child (W) j k) (n : l∈(B).cs) :
    (B).zones l (bud (W) j)=(B).zones l (tip (reserve (B)) k) := by
  have f:=color a mk child n
  rw [f]
  have alt := endpointsContact a (a.visitedFee mk).1
  have d:=(Docket.originalContact a)
  have kc:=(a.visitedFee mk).1
  have old := (W).oldZone (a:=h.front.desk) (a.onShelf (a.newTip mk)) l
  have on := (exclusive a.vault (a.annotation.rosterOrder.mem_iff.mpr kc)).2
  have act : tip (reserve (B)) k∈(rack (B)).axes := (maskLive _ on).1
  have e : (B).zones k (tip (reserve (B)) k)=true:=(maskAxis _ _ act).symm.trans on
  have p : (W).copied h.front.desk.vacant (tip (reserve (B)) k)=tip (W) k := by
    let f := (W).copied h.front.desk.vacant
    have z : f (tip (reserve (B)) k)=((W).link k).1 ∨ f (tip (reserve (B)) k)=((W).link k).2 := by
      rw [tip]
      split
      · rcases alt with ⟨q,_⟩|⟨q,_⟩
        · exact .inl q
        exact .inr q
      rcases alt with ⟨_,q⟩|⟨_,q⟩
      · exact .inr q
      exact .inl q
    rcases Slice.marks.mp z with left|right
    · change (W).sets k (f (tip (reserve (B)) k))=true at e
      rw [left] at e
      exact (Bool.false_ne_true ((d.both kc).2.1.symm.trans e)).elim
    exact right
  exact old.trans (congrArg ((W).sets l) p.symm)

#print axioms commonColor
#print axioms color
#print axioms central
end PortChart.Exit.Boundary
