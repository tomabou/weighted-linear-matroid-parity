import PortChartBoundaryDonor
import BoardFluxTogether
/-! Either orientation of an old deleted tip is a moved coordinate on
the full pivot. Its incident coefficients are tested in the pre-pivot
matrix, not the normalized table. -/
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
  (zero : Zero h.board v)
local notation "B" => h.board
local notation "W" => h.ledger
local notation "D₀" => bud h.ledger k
local notation "T₀" => tip h.ledger k
local notation "dep" => depth h.board.zones h.board.p h.board.cs

variable {m : Nat→Nat} {N : Nat→Nat→F}
  (busy : h.Busy u) (p : Folios sc u h.front h.ledger routes)
  (both : Double h.front.desk.shelf h.ledger)
  (prior : Archive u h.front h.ledger routes storage)
  (guarded : Guarded h u routes M N v)
  (mk : k∈h.board.new) (c : Child (reserve h.board) j k)
  (one : Only (h.board.installed h.board.matching) (h.board.X++h.board.C)
    (h.board.Y++h.board.T) m)
local notation "R₀" => reserve h.board
local notation "A₀" => h.restarted u routes

open Flow
variable {xs ys : List Nat} {α β γ : Nat→F}


theorem tagged {M : Nat→Nat→F}
    (q : Tight b.amount (amt b v) M) (hit : Raw b M i y) :
    b.amount i y=amt b v i+amt b v y := by
  rcases hit with h₀|h₀
  · rw [reflectSep,AddCommMonoid.add_comm];exact q _ _ h₀.2.2.2
  exact q _ _ h₀.2.2.2

include a pkt mk
theorem tipGate :
    ∃s₀,(T₀)∈originalList (B) (!s₀) ∧ (T₀)∈gates (B) s₀ ∧
      (gates (B) s₀).Nodup ∧ amt (B) v (T₀)= -v (T₀) := by
  have path:=ParityAugPrice.on_path a.annotation.d a.annotation.plan
  rcases gatePair a mk with ⟨mt,_⟩|⟨mt,_⟩
  · have q:=fromSlot a.annotation pkt (List.mem_append_left _ mt)
    exact ⟨false,path.1 mt,List.mem_filter.mpr ⟨q.1,decide_eq_true q.2.1⟩,
      List.filter_sublist.nodup a.annotation.grid,q.2.2⟩
  have q:=into pkt (List.mem_append_left _ mt)
  exact ⟨true,path.2 mt,q.1,pkt.basis.2.1,q.2⟩

omit pkt mk in
theorem wingTip (mx : x∈originalList (B) side)
    (mi : i∈originalList (B) (!side)) (on : (B).zones l i=true) :
    wing (B) side l x i ≠ 0 ↔ Touch h.front.desk.shelf.M x i := by
  rw [wingEq,ite_eq_left on]
  have dis:=(List.nodup_append.mp a.annotation.grid).2.2
  have ne : i≠x := fun q=>apartSide a mx (q ▸ mi)
  have pre : fullWing (B) side x i ≠ 0 ↔ panel (B) side x i≠0 := by
    cases side
    · have src : i∈(B).src:=List.mem_append_left _ mi
      change rightCoeff (B) x i≠0 ↔ (B).installed (B).matching i x≠0
      rw [rightCoeff,ite_eq_right ne,ite_eq_left src]
      grind only
    have ext : i∉(B).src:=fun act=>dis _ act _ (List.mem_append_left _ mi) rfl
    change leftCoeff (B) x i≠0 ↔ (B).installed (B).matching x i≠0
    rw [leftCoeff,column,ite_eq_right ext]
  rw [pre]
  constructor
  · intro nz
    cases side
    · exact .inr (by
        change (B).installed (B).matching i x≠0 at nz
        rw [Boundary.inside a.annotation mi mx] at nz
        exact nz)
    exact .inl (by
      change (B).installed (B).matching x i≠0 at nz
      rw [Boundary.inside a.annotation mx mi] at nz
      exact nz)
  exact fun contact=>(directOld a mx contact).2

theorem tipStart (rx : Pivot h.front.desk.shelf (W) k x)
    (external : (B).zones k y=false)
    (eq : (B).amount (T₀) y=amt (B) v (T₀)+amt (B) v y) :
    (B).amount x y=v x+amt (B) v y := by
  have d:=Docket.originalContact a
  have kc:=(a.visitedFee mk).1
  have rx₀:=(W).oldZone (a:=h.front.desk)
    (a.phase.base.escrow.loc.scope _ kc x rx.inside) k
  have z:=scale a mk (rx₀.trans rx.inside) external
  have wt:=(oldPaid a pkt mk).2
  have os : v x-dep x=H (W) x := by
    rcases partitionEdge a rx.hit.symm with row|column
    · exact baseHeight a pkt (Origin.first (side:=true) row.1) (fun _ _ act=>act)
    exact baseHeight a pkt (Origin.first (side:=false) column.2.1) (fun _ _ act=>act)
  have cash:=d.full rx
  rw [←d.fromTip kc] at cash
  have pay : v (T₀)=(W).p (T₀) := by
    have m:=(a.newTip mk)
    have regs:=ParityAugPrice.on_path a.annotation.d a.annotation.plan
    apply pkt.initial _
    rcases List.mem_append.mp m with x|y
    · exact List.mem_append_left _ (regs.1 x)
    exact List.mem_append_right _ (regs.2 y)
  obtain ⟨_,_,_,_,sidePay⟩:=tipGate a pkt mk
  grind only

#print axioms tagged
#print axioms tipGate
#print axioms wingTip
#print axioms tipStart
end PortChart.Exit.Boundary
