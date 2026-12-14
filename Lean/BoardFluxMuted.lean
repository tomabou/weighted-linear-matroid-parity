import BoardFluxSilentSeed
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


def Muted (a : h.Contact sc u) (N:Nat→Nat→F) (v:Nat→Lex P) :=
  ∀l∈h.board.new,∀side,∀x∈originalList h.board side,
    h.board.zones l x=true→Silent h.board v side l x→
    ∀y,(grove a).Away l y→h.board.amount x y=v x+amt h.board v y→
    Orthogonal (gates h.board side) (wing h.board side l x) N y

theorem Muted.hushed (t:Muted a N v) (color:Colored (B) N)
    (sym:∀i j,N i j=N j i) : Hushed h N v := by
  intro l ml side x mx on quiet y off ne fee
  rw [color.reflect sym]
  exact t _ ml _ _ mx on quiet y (.inl ⟨off,ne⟩) fee

include a pkt
theorem mutedStart : Muted a (imageOf (B) v M) v := by
  intro k mk side x mx on quiet y away fee
  have bx : x∈bank (B) side := (Origin.first mx).banked
  refine silenceSeed a pkt bx on quiet ?_ fee
  rcases away with ⟨off,_⟩|⟨l,ml,rfl⟩
  · exact outsideFull a pkt bx on quiet off fee
  have ne := neverTip a (k:=l) ml mx
  cases side
  · exact rightFull a pkt ml bx ne
  exact leftFull a pkt ml bx ne

theorem wingRhs (mx : x∈bank (B) side) :
    Rhs (B) v k x (v x) (gates (B) side) (wing (B) side k x) := by
  cases side
  · exact rightRhs a pkt mx
  exact leftRhs a pkt mx

theorem mutedTurn (rep:Replay a M v g N) (old : Muted a N v)
    (ml:l∈(B).new) (pv:Pivot g (W) l r) :
    Muted a (Flow.turn (B).amount (amt (B) v) ((B).zones l) N (tip (W) l) r) v := by
  intro k mk side x mx on quiet y away fee
  have rhs := wingRhs (k:=k) a pkt (Origin.first mx).banked
  have past := old k mk side x mx on quiet
  refine turnEq (rate a pkt ml pv) rep.fees rep.shell.sym rhs.ridge fee ?_ (past _ away fee)
  refine ⟨past _ (.inr ⟨l,ml,rfl⟩),?_⟩
  rintro ⟨i,m,live,xo⟩ hit
  obtain ⟨outside,off,ne⟩:=Garden.reverseGap rep.shell mk ml (receiverMark a ml pv)
    away (.inl (rhs i m live).1) xo hit
  exact ⟨outside _ (.inl on),fun _ mz nz=>outside _ (.inl (rhs _ mz nz).1),
    past _ (.inl ⟨off,ne⟩)⟩

end Boundary


#print axioms Boundary.mutedTurn
end PortChart.Exit
