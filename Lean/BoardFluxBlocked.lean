import BoardFluxTransport
import PortChartBoundaryRayProduct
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

variable {xs ys : List Nat} {α β : Nat→F} {ξ η : Lex P} {n f : Nat}


theorem budCopies (b : Proposal F (Lex P)) (k:Nat) :
    ∃s,bud (reserve b) k=copies b s k := by
  unfold bud
  split
  · exact ⟨true,rfl⟩
  exact ⟨false,rfl⟩

include a mk in
theorem blocked (mx : x∈bank (B) side) (mi : bud (W) k∈bank (B) (!side))
    (on : (B).zones k x=true) : panel (B) side x (bud (W) k)=0 := by
  obtain ⟨z,o,r⟩:=originAt mx
  obtain ⟨t,e⟩:=budCopies (B) k
  have cp : Origin (B) t (bud (W) k) (shadow (B) t k) (some k) := by rw [e];exact .copy mk
  have opp : t=(!side) := by
    have mt:=cp.banked
    have dis:=(List.nodup_append.mp a.annotation.grid).2.2
    cases t <;>cases side
    · exact False.elim (dis _ mi _ mt rfl)
    · rfl
    · rfl
    exact False.elim (dis _ mt _ mi rfl)
  subst t
  have closed : allows (B) (bud (W) k) (some k) x=false := by
    have ext:(B).zones k (bud (W) k)=false:=(grove a).outer _ mk
    simp only [allows,ext,on];decide
  rw [picture a.annotation r cp,closed,ite_eq_right (fun h=>Bool.false_ne_true h.2)]

include a mk
theorem closedLeft (mx : x∈(B).src) (mi : bud (W) k∈(B).target)
    (on : (B).zones k x=true) : leftCoeff (B) x (bud (W) k)=0 := by
  apply Classical.byContradiction
  intro nz
  rcases rowProject mx nz with e|⟨off,hit⟩
  · subst x;exact Bool.false_ne_true (((grove a).outer _ mk).symm.trans on)
  exact hit (blocked (side:=true) a mk mx (active a.annotation mi off) on)

theorem closedRight (my : y∈(B).beforeCols++(B).T) (mi : bud (W) k∈contraZone (B))
    (on : (B).zones k y=true) : rightCoeff (B) y (bud (W) k)=0 := by
  apply Classical.byContradiction
  intro nz
  rcases fromRight y mi nz with e|⟨mx,hit⟩
  · subst y;exact Bool.false_ne_true (((grove a).outer _ mk).symm.trans on)
  exact hit (blocked (side:=false) a mk my mx on)

end Boundary


#print axioms Boundary.closedRight
end PortChart.Exit
