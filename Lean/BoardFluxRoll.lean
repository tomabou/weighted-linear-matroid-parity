import BoardFluxRate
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

open ParityBridge ParityInsertAug ParityNonzero ParityConnectPivot
  PortChart.Boundary ParityBud
open ParityPivotDual (col)
open ParityShieldPort (depth)
namespace Boundary
variable {b : Proposal F (Lex P)} {v : Nat→Lex P} {M : Nat→Nat→F}
  {side : Bool} {o : Option Nat}
  (a : h.Contact sc u) (pkt : Packet h.board M v)
  (z : Origin h.board side i x o)

open PortPivot Flow
local notation "B" => h.board
local notation "W" => reserve h.board
local notation "T₀" => tip h.ledger k
local notation "D₀" => bud h.ledger k
variable {N : Nat→Nat→F} {g : Tray F} {r : Nat}
  (zero : Zero h.board v)
  (mk : k∈h.board.new) (busy : h.Busy u)
  (p : Folios sc u h.front h.ledger routes)
  (both : Double h.front.desk.shelf h.ledger)



local notation "T" => tip (W) k
local notation "C" => cross g.M
variable (state : Vault sc u g (reserve h.board)) (pv : Pivot g (reserve h.board) k r)
  (money : Tight h.board.amount (amt h.board v) N)
  (f : Tucked h.board v N g)

include a pkt mk state pv money f
theorem angleAt (mx:x∈(rack (B)).axes) (my:y∈(rack (B)).axes)
    (tie : (B).amount x y=amt (B) v x+amt (B) v y) :
    angle ((B).zones k) N (T) r x y = angle ((W).sets k) (C) (T) r x y := by
  have rt := rate a pkt mk pv
  have tipAx := currentTip a mk
  have recAx := receiverAxis a mk pv
  have denom : N r (T)=(C) r (T) := f recAx tipAx
    (by rw [reflectSep,rt.pivot,AddCommMonoid.add_comm])
  have same := maskAxis (B) k my
  change (W).sets k y=(B).zones k y at same
  by_cases both : (B).amount x (T)=amt (B) v x+amt (B) v (T) ∧
      (B).amount r y=amt (B) v r+amt (B) v y
  · rw [angle,angle,same,denom,f mx tipAx both.1,f recAx my both.2]
  have van : angle ((B).zones k) N (T) r x y=0 := by
    apply Classical.byContradiction
    intro hit
    obtain ⟨nx,ny,_⟩:=arcHit hit
    exact both ⟨money _ _ nx,money _ _ ny⟩
  rw [van]
  apply Eq.symm
  apply Classical.byContradiction
  intro hit
  obtain ⟨nx,ny,off⟩:=arcHit hit
  have l := frameBound a pkt state mx tipAx nx
  have u₁ := frameBound a pkt state recAx my ny
  have e := rt.symm y r
  have e₂ := rt.symm y (T)
  have f₁ := rt.pivot
  have m := rt.linear _ (same.symm.trans off)
  have t₁ := rt.tri x (T) y
  exact both (by grind only)

theorem Tucked.rolled (axes : g.axes=(rack (B)).axes) :
    Tucked (B) v (Flow.turn (B).amount (amt (B) v) ((B).zones k) N (T) r)
      (clear g (W) k r) := by
  intro x y mx my tie
  have reverse : (B).amount y x=amt (B) v y+amt (B) v x :=
    by rw [reflectSep,tie,AddCommMonoid.add_comm]
  rw [Flow.turn,Flow.close,ite_eq_left tie,clearTurn state pv (axes.symm ▸ mx) (axes.symm ▸ my),
    Flow.tilt,Flow.tilt,f mx my tie,angleAt a pkt mk state pv money f mx my tie,
    angleAt a pkt mk state pv money f my mx reverse]
end Boundary


#print axioms Boundary.Tucked.rolled
end PortChart.Exit
