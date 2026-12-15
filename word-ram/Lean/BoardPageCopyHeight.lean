import BoardPageCopy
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



include a z
theorem baseAxis : x∈h.front.desk.shelf.axes := by
  have mi := z.base a.annotation
  apply ((decks h).1.append (decks h).2).mem_iff.mpr
  cases side
  · exact List.mem_append_right _ mi
  exact List.mem_append_left _ mi

theorem baseDepth :
    depth h.board.zones h.board.p h.board.cs x =
      depth h.ledger.sets h.ledger.q h.ledger.cs x := by
  have mx := baseAxis a z
  suffices ∀ L, depth h.board.zones h.board.p L x=depth h.ledger.sets h.ledger.q L x from
    this h.board.cs
  intro L
  induction L with
  | nil => rfl
  | cons m L ih =>
    have same : h.board.zones m x=h.ledger.sets m x :=
      h.ledger.oldZone (a:=h.front.desk) mx _
    rw [depth,depth,same,ih]
    rfl

include pkt
theorem baseHeight (mono : ∀ j∈h.board.cs,h.board.zones j i=true→h.board.zones j x=true) :
    v i - depth h.board.zones h.board.p h.board.cs i = H h.ledger x := by
  have eq := basePay a pkt z
  unfold Proposal.amount at eq
  rw [ParityShieldPort.diff mono,baseDepth a z] at eq
  change _=h.board.a x-depth h.ledger.sets h.ledger.q h.ledger.cs x
  grind only

#print axioms baseAxis

end Boundary


#print axioms Boundary.baseHeight
end PortChart.Exit
