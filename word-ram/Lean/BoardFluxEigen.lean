import BoardFluxBlocked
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


local notation "T" => tip (W) k
include a pkt mk
theorem leftFull (mx : x∈(B).src) (diff:x≠T) :
    Orthogonal (B).target (leftCoeff (B) x) (reflected (B) M) (T) := by
  rcases List.mem_append.mp (selectedTip mk) with old|new
  · obtain ⟨am,no⟩:=source pkt.exchange a.annotation.sized.1 old
    have az : (T)∈contraZone (B) := List.mem_filter.mpr
      ⟨(fromSlot a.annotation pkt old).1,decide_eq_true no⟩
    rw [Orthogonal,fullRow pkt mx az,leftCoeff,column,ite_eq_left am,ite_eq_right (Ne.symm diff)]
  have mt:=(into pkt new).1
  apply zero_lin
  intro i mi
  have zero : reflected (B) M i (T)=0 := by
    rw [reflected,ite_eq_right (fun z=>oppositeBanks mt z.2),ite_eq_right (fun z=>oppositeBanks mi z.2)]
  rw [zero];grind only

theorem rightFull (my : y∈(B).beforeCols++(B).T) (diff:y≠T) :
    Orthogonal (contraZone (B)) (rightCoeff (B) y) (reflected (B) M) (T) := by
  rcases List.mem_append.mp (selectedTip mk) with old|new
  · obtain ⟨_,no⟩:=source pkt.exchange a.annotation.sized.1 old
    apply zero_lin
    intro i mi
    have zero : reflected (B) M i (T)=0 := by
      rw [reflected,ite_eq_right (fun z=>oppositeBanks z.1 mi),ite_eq_right (fun z=>no z.1)]
    rw [zero];grind only
  have mt:=(into pkt new).1
  have fresh := pkt.exchange.fresh _ new
  refine Eq.trans (b:=lin (contraZone (B)) (fun j=>rightCoeff (B) y j * reflected (B) M (T) j))
    (congr_lin _ (fun _ _=>by rw [reflection])) ?_
  rw [fullColumn a.annotation pkt my mt,rightCoeff,ite_eq_right (Ne.symm diff),ite_eq_right fresh]
  grind only

end Boundary


#print axioms Boundary.rightFull
end PortChart.Exit
