import BoardFluxGrid
import ForestCorner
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



def Tucked (b : Proposal F (Lex P)) (v : Nat→Lex P) (N : Nat→Nat→F) (g : Tray F) :=
  ∀{x y},x∈(rack b).axes→y∈(rack b).axes→b.amount x y=amt b v x+amt b v y→
    N x y=cross g.M x y

theorem physicalPrice (pkt : Packet b M v) (m:x∈(rack b).axes) :
    amt b v x=(reserve b).p x := pkt.final _ ((rackAxes b).subset m)

include a pkt
theorem physicalTie (mx:x∈(rack (B)).axes) (my:y∈(rack (B)).axes) :
    (B).amount x y=amt (B) v x+amt (B) v y ↔
    sep (W).sets (W).q (W).cs x y=(W).p x+(W).p y := by
  rw [←a.annotation.separation mx my,physicalPrice pkt mx,physicalPrice pkt my]
  rfl

theorem framed (stable : Stable (B) M v) : Tucked (B) v (imageOf (B) v M) (rack (B)) := by
  intro x y mx my tie
  rw [imageOf,Flow.close,ite_eq_left tie]
  have sp:=a.vault.grounded.sparse
  have row {x} (q:x∈(B).rows) : x∈(B).target := List.mem_append_left _ q
  have col {x} (q:x∈(B).cols) : x∈contraZone (B) :=
    List.mem_filter.mpr ⟨a.annotation.carryOver (List.mem_append_right _ q),
      decide_eq_true (a.annotation.plan.post _ q)⟩
  rcases List.mem_append.mp ((rackAxes (B)).subset mx) with rx|cx <;>
    rcases List.mem_append.mp ((rackAxes (B)).subset my) with ry|cy
  · rw [reflected,ite_eq_right (fun z=>oppositeBanks (row ry) z.2),
      ite_eq_right (fun z=>oppositeBanks (row rx) z.2),cross_row sp ((rackRows (B)).symm.subset rx)]
    exact Eq.symm (Classical.byContradiction (fun ne=>
      Shelf.noCross sp ((rackRows (B)).symm.subset ry) (sp.2 _ _ ne).2))
  · rw [mirrorAt (row rx) (col cy),cross_row sp ((rackRows (B)).symm.subset rx)]
    exact (stable _ rx _ cy tie).symm
  · rw [reflection,mirrorAt (row ry) (col cx),cross_swap,cross_row sp ((rackRows (B)).symm.subset ry)]
    exact (stable _ ry _ cx (by rw [reflectSep,tie,AddCommMonoid.add_comm])).symm
  rw [reflected,ite_eq_right (fun z=>oppositeBanks z.1 (col cx)),ite_eq_right (fun z=>oppositeBanks z.1 (col cy)),
    cross_col sp ((rackCols (B)).symm.subset cy)]
  exact Eq.symm (Classical.byContradiction (fun ne=>
    Shelf.noCross sp (sp.2 _ _ ne).1 ((rackCols (B)).symm.subset cx)))

theorem Tucked.finalized (f : Tucked (B) v N (h.restarted u routes).desk.shelf)
    (sym : ∀x y,N x y=N y x) : StablePost h u routes N v := by
  intro x y mx my raw tie
  have ay:=(rackAxes (B)).symm.subset my
  have ax:=(rackAxes (B)).symm.subset mx
  refine ⟨(cross_touch (a.lastVault routes).grounded.sparse _ _).mp ?_,
    (physicalTie a pkt ax ay).mp tie⟩
  rw [←f ax ay tie]
  rcases raw with ⟨_,_,_,n⟩|⟨_,_,_,n⟩
  · rw [sym];exact n
  exact n
end Boundary


#print axioms Boundary.Tucked.finalized
end PortChart.Exit
