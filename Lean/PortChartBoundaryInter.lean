import PortChartBoundarySpin
import BoardFluxBridge
/-! The old cell is either visible in the true-child × true-child
block, or its entire value returns at the new parent tip. -/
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


local notation "TK" => tip (reserve h.board) k
def raysMeet (b : Proposal F (Lex P)) (M : Nat→Nat→F) (v : Nat→Lex P)
    (k j l x y : Nat) :=
    mix b.target (contraZone b) (leftRay b j x) (rightRay b l y) (reflected b M)≠0 ∨
    (b.amount (tip (reserve b) k) y=amt b v (tip (reserve b) k) + v y ∧
      mix [tip (reserve b) k] (contraZone b) (fun _=>1) (rightRay b l y) (reflected b M)≠0) ∨
    (b.amount x (tip (reserve b) k)=v x+amt b v (tip (reserve b) k) ∧
      mix b.target [tip (reserve b) k] (leftRay b j x) (fun _=>1) (reflected b M)≠0)

include a pkt
theorem oldCost (mx : x∈(B).beforeRows) (my : y∈(B).beforeCols)
    (xy : ((W).wires h.front.desk).edge x y) :
    (B).amount x y=v x+v y := by
  have R : Origin (B) true x x none:=.first mx
  have C : Origin (B) false y y none:=.first my
  rw [pkt.initial _ (List.mem_append_left _ mx),pkt.initial _ (List.mem_append_right _ my)]
  exact ((W).zonesSep (a:=h.front.desk) (baseAxis a R) (baseAxis a C)).trans xy.2

include mk p
theorem interiorMix (mx : x∈(B).beforeRows) (my : y∈(B).beforeCols)
    (d₀ : Child (W) j k) (e₀ : Child (W) l k) (ne : j≠l)
    (xi : (W).sets j x=true) (yi : (W).sets l y=true)
    (xy : ((W).wires h.front.desk).edge x y)
    (edge : (B).M x y≠0)
    (skip : x∈h.sites→ (B).matching x≠y) : raysMeet (B) M v k j l x y := by
  have R : Origin (B) true x x none:=.first mx
  have C : Origin (B) false y y none:=.first my
  have xx:=(oldMask a R j).trans xi
  have yy:=(oldMask a C l).trans yi
  have xo:=beside a e₀ d₀ ne.symm xx
  have yo:=beside a d₀ e₀ ne yy
  have eq:=rectangle a.annotation pkt R.banked C.banked xx xo yo yy
  rw [Boundary.inside a.annotation mx my] at eq
  unfold raysMeet
  by_cases active:mix (B).target (contraZone (B)) (leftRay (B) j x)
      (rightRay (B) l y) (reflected (B) M)≠0
  · exact .inl active
  have rest : mix (B).target (contraZone (B)) (leftAway (B) j x)
      (rightAway (B) l y) (reflected (B) M)≠0 := by
    intro e;rw [e] at eq;grind only
  have xT : x≠TK:=fun q=>Bool.false_ne_true ((externalTip a mk d₀).symm.trans (q ▸ xx))
  have yT : y≠TK:=fun q=>Bool.false_ne_true ((externalTip a mk e₀).symm.trans (q ▸ yy))
  have fee:=oldCost a pkt mx my xy
  exact Or.inr (spinOut a pkt R.banked C.banked xT yT fee rest
    (fun _ mi ui _ mr vr nz=>tipCorrection a pkt p mk mx my d₀ e₀ ne xi yi xy
      xo yo skip fee mi ui mr vr nz))

#print axioms oldCost
#print axioms interiorMix
end PortChart.Exit.Boundary
