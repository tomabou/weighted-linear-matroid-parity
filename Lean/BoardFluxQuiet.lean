import BoardFluxWing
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



include a
theorem allTri : ∀i j l,(B).amount i l≤(B).amount i j+(B).amount j l :=
  ForestLine.CutShear.triangle (S:=(B).zones)
    (q:=(B).p) (cs:=(B).cs) (fun j mj=>(a.paid j mj).1)

include pkt in
theorem startWing (r : Rhs (B) v j x ξ xs α) (q : Null (B) v j x ξ xs α M) :
    QuietSide (B) v j x ξ xs α (imageOf (B) v M) := by
  intro l ml lo fee
  refine Eq.trans (congr_lin _ ?_) (q _ ml lo fee)
  intro i mi
  by_cases tie : (B).amount i (tip (W) l)=amt (B) v i+amt (B) v (tip (W) l)
  · rw [imageOf,Flow.close,ite_eq_left tie]
  by_cases off : α i=0
  · rw [off]
    grind only
  have empty : reflected (B) M i (tip (W) l)=0 := by
    apply Classical.byContradiction
    intro nz
    have bound := rawBound pkt (represented.mp nz)
    have dis := allTri a x i (tip (W) l)
    have top := (r i mi off).2
    grind only
  rw [imageOf,Flow.close,ite_eq_right tie,empty]

include mk
variable (d : Direct h.ledger j k)
  (r₁ : Rhs h.board v j x ξ xs α)
  (q₁ : QuietSide h.board v j x ξ xs α N)
  (shell : (grove a).Shell N)
  (live : Tight h.board.amount (amt h.board v) N)
  (ml : l∈h.board.new)
  (shape : Flow.Shape h.board.amount (amt h.board v) (h.board.zones l)
    (tip (reserve h.board) l) r)
local notation "T" => tip (W) l

include d r₁ q₁ shell ml
theorem safeWing (src : ∀y∈ys,β y≠0→(B).zones k y=true) (r : Nat) :
    Safe (B).amount (amt (B) v) x ξ xs ys α β N ((B).zones l) (T) r := by
  intro i mi ni y my ny hit fee
  obtain ⟨adj,_,off⟩:=arcHit hit
  exact q₁ _ ml (arcBelow a mk d shell ml (r₁ i mi ni).1 (src _ my ny) adj off) fee

include live shape
theorem nextWing :
    QuietSide (B) v j x ξ xs α
      (Flow.turn (B).amount (amt (B) v) ((B).zones l) N (T) r) := by
  intro n mn lo fee
  have old:=q₁ n mn lo fee
  have ix : (B).zones k (tip (W) n)=true :=
    (keyLow a mk d).2 _ (lo _ ((grove a).tip _ mn))
  by_cases seen : ∃i∈xs,α i≠0 ∧ angle ((B).zones l) N (T) r i (tip (W) n)≠0
  · obtain ⟨i,mi,nz,act⟩:=seen
    have v₁:=arcBelow a mk d shell ml (r₁ _ mi nz).1 ix (arcHit act).1 (arcHit act).2.2
    refine turnEq shape live shell.sym r₁.ridge fee ?_ old
    exact ⟨q₁ l ml v₁,fun _ hit=>False.elim (hit (shell.blank n mn l ml))⟩
  refine Eq.trans (congr_lin _ ?_) old
  intro i mi
  by_cases dead : α i=0
  · rw [dead];grind only
  have first : angle ((B).zones l) N (T) r i (tip (W) n)=0 :=
    Classical.byContradiction (fun nz=>seen ⟨i,mi,dead,nz⟩)
  have second : angle ((B).zones l) N (T) r (tip (W) n) i=0 :=
    arcZero (.inl (shell.blank n mn l ml))
  rw [Flow.turn,Flow.close]
  split
  · rw [Flow.tilt,first,second];grind only
  next no =>
    have van : N i (tip (W) n)=0 := Classical.byContradiction (fun nz=>no (live _ _ nz))
    rw [van]
end Boundary


#print axioms Boundary.nextWing
end PortChart.Exit
