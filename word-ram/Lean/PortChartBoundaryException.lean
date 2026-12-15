import PortChartBoundaryLateral
/-! In the correction rectangle, a nonzero term not involving the
new parent tip would supply two distinct old parent terminals. -/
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

open ForestLine.CutShear (triangle strict)
open ParityTight (sep_symm)

include a
theorem march (fee : (B).amount x y=v x+v y)
    (run : Exact (B).zones (B).p (B).cs v (amt (B) v) x y i r)
    (e₀ : Child (W) l k) (xo : (B).zones l x=false) (ro : (B).zones l r=false) :
    (B).zones l i=false := by
  have nn : ∀k∈(B).cs,0≤(B).p k:=fun _ m=>(a.paid _ m).1
  have base : (B).amount x r=(B).amount x i + (B).amount i r := by
    have z := triangle (S:=(B).zones) nn x i r
    have w := triangle (S:=(B).zones) nn x r y
    have u := sep_symm (B).zones (B).p (B).cs y r
    unfold Proposal.amount at fee ⊢
    have u₁:=run.left;have u₂:=run.middle;have u₃:=run.right
    grind only
  apply Classical.byContradiction
  intro n
  have bad:=strict nn e₀.key (a.paid l e₀.key) (xo.trans ro.symm)
    (show (B).zones l i≠(B).zones l r from fun eq=>n (eq.trans ro))
  unfold Proposal.amount at base
  grind only

include pkt 
theorem traceCost (mx : x∈(B).src) (my : y∈(B).beforeCols++(B).T)
    (fee : (B).amount x y=v x+v y) (mi : i∈(B).target) (ui : leftCoeff (B) x i≠0)
    (mr : r∈contraZone (B)) (vr : rightCoeff (B) y r≠0)
    (nz : reflected (B) M i r≠0) :
    Exact (B).zones (B).p (B).cs v (amt (B) v) x y i r := by
  have nn : ∀k∈(B).cs,0≤(B).p k:=fun _ m=>(a.paid _ m).1
  refine exactOf nn fee (leftCost a pkt mx mi ui) ?_ (rightCost a pkt my mr vr)
  have nr : r∉(B).target:=fun m=>oppositeBanks m mr
  rw [mirrorAt mi mr] at nz
  have pre:=pkt.raw _ mi _ (List.mem_filter.mp mr).1 nr nz
  unfold amt PortChart.Boundary.moved col
  rw [ite_eq_left mi,ite_eq_right nr]
  exact pre

include mk p
theorem tipCorrection (mx : x∈(B).beforeRows) (my : y∈(B).beforeCols)
    (d₀ : Child (W) j k) (e₀ : Child (W) l k) (ne : j≠l)
    (xi : (W).sets j x=true) (yi : (W).sets l y=true)
    (xy : ((W).wires h.front.desk).edge x y)
    (xo : (B).zones l x=false) (yo : (B).zones j y=false)
    (skip : x∈h.sites→ (B).matching x≠y)
    (fee : (B).amount x y=v x+v y) (mi : i∈(B).target) (ui : leftAway (B) j x i≠0)
    (mr : r∈contraZone (B)) (vr : rightAway (B) l y r≠0)
    (nz : reflected (B) M i r≠0) :
    i=tip (R₀) k ∨ r=tip (R₀) k := by
  by_cases iT : i=tip (R₀) k
  · exact .inl iT
  right
  apply Classical.byContradiction
  intro rT
  have R : Origin (B) true x x none:=.first mx
  have C : Origin (B) false y y none:=.first my
  have xx:=(oldMask a R j).trans xi
  have yy:=(oldMask a C l).trans yi
  have xk := (oldMask a R k).trans (d₀.below _ xi)
  have yk := (oldMask a C k).trans (e₀.below _ yi)
  have io : (B).zones j i=false := Bool.eq_false_iff.mpr (fun e=>ui (ite_eq_left e))
  have ro : (B).zones l r=false := Bool.eq_false_iff.mpr (fun e=>vr (ite_eq_left e))
  rw [leftAway,ite_eq_right (Bool.eq_false_iff.mp io)] at ui
  rw [rightAway,ite_eq_right (Bool.eq_false_iff.mp ro)] at vr
  have run:=traceCost a pkt R.banked C.banked fee mi ui mr vr nz
  have fixed := run.fixed _ (ports a.annotation mk).mem (a.paid _ (a.visitedFee mk).1)
    (xk.trans yk.symm)
  have ex:=march a fee run e₀ xo ro
  have fee' : (B).amount y x=v y+v x := by
    rw [Proposal.amount,sep_symm];change (B).amount x y=_;rw [fee];grind only
  have er:=march a fee' run.rev d₀ yo io
  have ax : i≠x := fun e=>Bool.false_ne_true (io.symm.trans ((congrArg _ e).trans xx))
  have ay : r≠y := fun e=>Bool.false_ne_true (ro.symm.trans ((congrArg _ e).trans yy))
  obtain ⟨na,ha⟩:=(rowProject (show x∈(B).src from R.banked) ui).resolve_left ax
  obtain ⟨ma,hb⟩:=(fromRight _ mr vr).resolve_left ay
  have nmr : r∉(B).target:=fun q=>oppositeBanks q mr
  have ai:=run.left
  have bi:=run.right
  unfold amt PortChart.Boundary.moved col at ai bi
  rw [ite_eq_left mi,ite_eq_right na] at ai
  rw [ite_eq_right nmr,ite_eq_left ma] at bi
  have cy:=sideEscape (side:=true) a pkt p mk mx (active a.annotation mi na) d₀ e₀ ne xi yi
    xy (fixed.1.trans xk) io ex iT ha (by unfold Proposal.amount;grind only)
  have cx:=sideEscape (side:=false) a pkt p mk my ma e₀ d₀ ne.symm yi xi (Slice.reverseEdge xy)
    (fixed.2.trans yk) ro er rT hb (by unfold Proposal.amount;grind only)
  have far:= (a.forcedMate p (a.visitedFee mk).1 e₀ d₀ ne.symm yi xi
    (Slice.reverseEdge xy) cx).resolve_right (skip cx.1)
  have other :=a.forcedMate p (a.visitedFee mk).1 d₀ e₀ ne xi yi xy cy
  have leave : (W).sets k ((B).matching y)=false := by
    rcases other with h₀|h₀
    · exact h₀
    have back:=(a.oldMatch.inv _ cy.1)
    exact (skip cx.1 (by simpa only [h₀] using back)).elim
  have eq:=a.sameOld mk cx (d₀.below _ xi) far ⟨cy.1,e₀.below _ yi,leave⟩
  exact Bool.false_ne_true (xo.symm.trans ((congrArg _ eq).trans yy))

#print axioms march
#print axioms traceCost
#print axioms tipCorrection
end PortChart.Exit.Boundary
