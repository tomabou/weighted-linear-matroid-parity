import BoardFluxHush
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


def fullWing (b : Proposal F (Lex P)) (side:Bool) (x:Nat) :=
  if side then leftCoeff b x else rightCoeff b x

theorem wingEq (b:Proposal F (Lex P)) (side:Bool) (k x i:Nat) :
    wing b side k x i=(if b.zones k i then fullWing b side x i else 0) := by
  cases side <;> rfl

theorem oppositeGate (b:Proposal F (Lex P)) (side:Bool) (mi:i∈gates b side) :
    i∉gates b (!side) := by
  cases side
  · exact fun yes=>oppositeBanks yes mi
  exact oppositeBanks mi

theorem sameShade (m:i∈gates b side) (n:y∉gates b (!side)) : reflected b M i y=0 := by
  have off:=oppositeGate b side m
  cases side
  · exact ite_eq_right (fun t=>off t.1) |>.trans (ite_eq_right (fun t=>n t.1))
  exact ite_eq_right (fun t=>n t.2) |>.trans (ite_eq_right (fun t=>off t.2))

theorem neverTip (a : h.Contact sc u) (mk : k∈h.board.new)
    (mx : x∈originalList h.board side) : x≠tip (W) k := by
  have p : (tip (W) k)∈(B).C++(B).T := by
    rw [tip]
    split
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,current mk,rfl⟩)
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_,current mk,rfl⟩)
  have nd : ((B).beforeRows++(B).C++((B).beforeCols++(B).T)).Nodup := a.annotation.grid
  obtain ⟨nr,nc,dis⟩:=List.nodup_append.mp nd
  cases side <;> rcases List.mem_append.mp p with m|m
  · exact fun e=>dis _ (List.mem_append_right _ m) _ (List.mem_append_left _ mx) e.symm
  · exact (List.nodup_append.mp nc).2.2 _ mx _ m
  · exact (List.nodup_append.mp nr).2.2 _ mx _ m
  exact dis _ (List.mem_append_left _ mx) _ (List.mem_append_right _ m)

include a pkt
theorem fullLow (mx:x∈bank (B) side)
    (mi:i∈gates (B) side) (nz:fullWing (B) side x i≠0) :
    (B).amount x i≤v x-amt (B) v i := by
  cases side
  · exact rightCost a pkt mx mi nz
  exact leftCost a pkt mx mi nz

theorem lostGate (mx:x∈bank (B) side) (on:(B).zones k x=true)
    (quiet:Silent (B) v side k x)
    (mi:i∈gates (B) side) (off:(B).zones k i=false)
    (fee:(B).amount x i=v x-amt (B) v i) :
    fullWing (B) side x i=0 := by
  have ne : i≠x := by rintro rfl;exact Bool.false_ne_true (off.symm.trans on)
  apply Classical.byContradiction
  intro nz
  cases side
  · rcases fromRight x mi nz with e|⟨m,hit⟩
    · exact ne e
    have miss : i∉(B).target := oppositeGate _ false mi
    exact hit (quiet i m off (by
      unfold amt PortChart.Boundary.moved col at fee
      rw [ite_eq_right miss,ite_eq_left m] at fee;grind only))
  rcases rowProject mx nz with e|⟨m,hit⟩
  · exact ne e
  have mt : i∈(B).target := mi
  change i∉(B).src at m
  exact hit (quiet i (active a.annotation mi m) off (by
    unfold amt PortChart.Boundary.moved col at fee
    rw [ite_eq_left mt,ite_eq_right m] at fee;grind only))

end Boundary


#print axioms Boundary.lostGate
end PortChart.Exit
