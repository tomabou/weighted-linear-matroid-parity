import BoardFluxSilent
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


variable (mx : x∈bank h.board side) (on:h.board.zones k x=true)
  (quiet:Silent h.board v side k x)

include a mx on quiet
theorem keptGate (mi:i∈gates (B) (!side)) (off:(B).zones k i=false)
    (fee:(B).amount x i=v x+amt (B) v i) :
    fullWing (B) side x i=0 := by
  have ne : i≠x := by rintro rfl;exact Bool.false_ne_true (off.symm.trans on)
  cases side
  · change rightCoeff (B) x i=0
    have yes : i∈(B).target := mi
    rw [rightCoeff,ite_eq_right ne]
    split
    next m =>
      have val : (B).installed (B).matching i x=0 := quiet i m off (by
        unfold amt PortChart.Boundary.moved col at fee
        rw [ite_eq_left yes,ite_eq_left m] at fee;grind only)
      rw [val];grind only
    rfl
  change leftCoeff (B) x i=0
  have m : i∈contraZone (B) := mi
  have no : i∉(B).target := fun v=>oppositeBanks v m
  rw [leftCoeff,column]
  split
  · rfl
  next out =>
    have mem := (List.mem_append.mp (List.mem_filter.mp m).1).resolve_left out
    exact quiet i mem off (by
      unfold amt PortChart.Boundary.moved col at fee
      rw [ite_eq_right no,ite_eq_right out] at fee;grind only)

include pkt
theorem outsideFull (off:(B).zones k y=false)
    (fee:(B).amount x y=v x+amt (B) v y) :
    Orthogonal (gates (B) side) (fullWing (B) side x) (reflected (B) M) y := by
  by_cases other:y∈gates (B) (!side)
  · have v₀:=keptGate a mx on quiet other off fee
    cases side
    · change rightCoeff (B) x y=0 at v₀
      refine Eq.trans (b:=lin (contraZone (B)) (fun i=>rightCoeff (B) x i*reflected (B) M y i))
        (congr_lin _ (fun _ _=>by rw [reflection];rfl)) ?_
      rw [fullColumn a.annotation pkt mx other,v₀];grind only
    exact (fullRow pkt mx other).trans v₀
  apply zero_lin
  intro i mi
  rw [sameShade mi other];grind only

theorem silenceSeed (old : Orthogonal (gates (B) side)
      (fullWing (B) side x) (reflected (B) M) y)
    (fee:(B).amount x y=v x+amt (B) v y) :
    Orthogonal (gates (B) side) (wing (B) side k x) (imageOf (B) v M) y := by
  refine Eq.trans (congr_lin _ ?_) old
  intro i mi
  rw [wingEq]
  by_cases empty : fullWing (B) side x i=0
  · rw [empty];split <;>grind only
  by_cases van : reflected (B) M i y=0
  · rw [imageOf,Flow.close,van];split <;>grind only
  have low := fullLow a pkt mx mi empty
  have bound := rawBound pkt (represented.mp van)
  have tri := allTri a x i y
  have first : (B).amount x i=v x-amt (B) v i := by grind only
  have second : (B).amount i y=amt (B) v i+amt (B) v y := by grind only
  have active : (B).zones k i=true := Classical.byContradiction
    (fun off=>empty (lostGate a pkt mx on quiet mi (Bool.eq_false_iff.mpr off) first))
  rw [ite_eq_left active,imageOf,Flow.close,ite_eq_left second]

end Boundary


#print axioms Boundary.silenceSeed
end PortChart.Exit
