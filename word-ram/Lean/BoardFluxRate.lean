import BoardFluxTurn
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
local notation "D" => bud (W) k
variable (active : (B).zones k r=true)

include a mk
theorem pairSide : ∃s,copies (B) (!s) k=(T) ∧ copies (B) s k=(D) := by
  unfold tip bud
  split
  · exact ⟨true,rfl,rfl⟩
  exact ⟨false,rfl,rfl⟩

theorem alignedRate (active : (B).zones k r=true) (outside : (B).zones k y=false) :
    (B).amount y r=(B).amount y (T)+(B).amount (T) r := by
  obtain ⟨side,t,d⟩:=pairSide a mk
  have own : (B).zones k (T)=true := (grove a).tip k mk
  have off : (B).zones k (D)=false := (grove a).outer k mk
  have ext := (congrArg ((B).zones k) d).trans off
  have u₁ := budDist a mk ext active outside
  have u₂ := budDist a mk ext own outside
  have u₃ := tipDist a mk ext active
  rw [t] at u₃
  rw [reflectSep (B) y r,reflectSep (B) y (T),reflectSep (B) (T) r]
  grind only

variable (state : Vault sc u g (reserve h.board)) (pv : Pivot g (reserve h.board) k r)
include pv
theorem receiverAxis : r∈(rack (B)).axes :=
  a.vault.scope _ pv.key _ pv.inside

theorem receiverMark : (B).zones k r=true :=
  (maskAxis (B) k (receiverAxis a mk pv)).symm.trans pv.inside

include pkt
theorem rate : Flow.Shape (B).amount (amt (B) v) ((B).zones k) (T) r where
  symm := reflectSep (B)
  tri := ForestLine.CutShear.triangle (S:=(B).zones)
    (q:=(B).p) (cs:=(B).cs) (fun j mj=>(a.paid j mj).1)
  pivot := (physicalTie a pkt (currentTip a mk) (receiverAxis a mk pv)).mpr pv.tight
  linear := fun _=>alignedRate a mk (receiverMark a mk pv)

omit mk pv in
theorem frameBound (state : Vault sc u g (W)) (mx:x∈(rack (B)).axes) (my:y∈(rack (B)).axes)
    (ne : cross g.M x y≠0) : (B).amount x y≤amt (B) v x+amt (B) v y := by
  rw [←a.annotation.separation mx my,physicalPrice pkt mx,physicalPrice pkt my]
  rcases (cross_touch state.grounded.sparse _ _).mp ne with left|right
  · exact state.dual _ _ left
  rw [ParityTight.sep_symm,AddCommMonoid.add_comm]
  exact state.dual _ _ right
end Boundary


#print axioms Boundary.rate
end PortChart.Exit
