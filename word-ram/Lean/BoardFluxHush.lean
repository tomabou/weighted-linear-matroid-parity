import BoardFluxNull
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


def gates (b : Proposal F (Lex P)) (side : Bool) :=
  if side then b.target else contraZone b

def wing (b : Proposal F (Lex P)) (side : Bool) (j x : Nat) :=
  if side then leftRay b j x else rightRay b j x

def Silent (b : Proposal F (Lex P)) (v : Nat→Lex P) (side : Bool) (j x : Nat) :=
  ∀z∈bank b (!side), b.zones j z=false→ b.amount x z=v x+v z→panel b side x z=0

def Hushed (h : Harvest F P) (N : Nat→Nat→F) (v : Nat→Lex P) :=
  ∀l∈h.board.new,∀side,∀x∈originalList h.board side,
    h.board.zones l x=true→Silent h.board v side l x→
    ∀y,h.board.zones l y=false→y≠bud (reserve h.board) l→
    h.board.amount x y=v x+amt h.board v y→
    Orthogonal (gates h.board side) (wing h.board side l x) (reflected h.board N) y

theorem Colored.reflect (color : Colored b N) (sym : ∀i j,N i j=N j i) :
    reflected b N=N := by
  funext i j
  by_cases row : i∈b.target ∧ j∈contraZone b
  · exact mirrorAt row.1 row.2
  by_cases col : j∈b.target ∧ i∈contraZone b
  · rw [reflection,mirrorAt col.1 col.2,sym]
  rw [reflected,ite_eq_right row,ite_eq_right col]
  exact Eq.symm (Classical.byContradiction (fun nz=>(color i j nz).elim row col))

end Boundary


#print axioms Boundary.Colored.reflect
end PortChart.Exit
