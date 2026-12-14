import PortEpochLaneFirst
import PortArchiveAccept
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! All algebraic and numerical preconditions of crossing preparation
follow on the stocked live state. Inactive link cells use (0,0), rather
than a total off-board input oracle. -/
namespace PortStrips
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart (Job Cmd)
open PortBill (physical lines)
open PortAtlas (Cycle Panel BootBound)
open PortFreshPairs (queue all clear quota)
open FiveStore (Store eval)
open ForestLine.Executable (Desk)
open TensorBlocks (Table)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {orig x : Ctrl F P} {c b : Cycle F P} {t : Table}
    {s out : Store F} {rec : PortLedger.Record} {k g W : Nat} {xs : List Nat}


open PortGauge.Trim.Yard.Ink (Dormant)
open PortGauge.Reroll (control controlEq)
open PortChart.Exit (Harvest)
open PortEpoch (contact)
open StencilPort (header)
open PortClipVacant (Pair)
variable {i j R Z : Nat} {notes : Nat→List Nat}

theorem controlRoom (boot : PortRosterBootPC.Ready t price D orig) :
    control t D.u.n+17≤orig.index 2 := by
  let q := boot.toSorted.fresh.live
  have hi := boot.opened.loaded.space.high
  have b := q.order.base
  have n : 64≤D.N := by unfold Job.N;have := D.positive;omega
  have r := (q.leftCoeff 0 (by omega)).2.1
  have c := q.cacheEnd
  change orig.index (header t+1)+D.N*D.N≤orig.index (header t+2) at b
  change orig.index (header t+2)+0<orig.index (header t+6) at r
  change orig.index (header t+6)+D.N≤orig.index 2 at c
  have scale := Nat.mul_le_mul_right D.N n
  have h := PortRoster.bounds t D.u
  rw [controlEq]
  change header t+8+44*D.N+17≤orig.index 2
  unfold PortFreshBank.top PortFreshBank.base at hi
  omega

theorem Lane.valid (h : Lane D c s) (tied : PortEpoch.Tied D c)
    (ok : (contact c notes i j).Contact D.sc D.u) :
    ∀k∈c.purse.cs,k+c.desk.vacant<physical D.u.n/2 := by
  have size := PortEpoch.room (D:=D) tied.forest ok.phase.base.escrow.unique
  have top : c.desk.vacant≤14*lines D.u.m D.u.n := boundedSpare h.high
  have room := (PortBill.dimensions D.legal.1 D.m).2
  intro k m
  have low := h.keys k m
  omega

theorem Lane.idle (h : Lane D c s) (ok : (contact c notes i j).Contact D.sc D.u)
    (l : 49≤R) : Dormant false x c.purse R (physical D.u.n) c.desk.vacant Z := by
  apply Dormant.empty l (fun k _=>h.off k)
  intro k e
  by_cases m : k∈c.purse.cs
  · have room := (PortBill.dimensions D.legal.1 D.m).2
    have p : (c.purse.link k).1 ∈ c.desk.shelf.axes ∧ (c.purse.link k).2 ∈ c.desk.shelf.axes :=
      ok.phase.base.escrow.toNetwork.axes m
    have a := h.high _ p.1
    have b := h.high _ p.2
    omega
  rw [h.off k m]
  have big : 0<physical D.u.n := by unfold physical;have := D.positive;omega
  exact ⟨big,big⟩

theorem Lane.free (h : Lane D c s) (ok : (contact c notes i j).Contact D.sc D.u) :
    PortTwin.Vacant (eval s) (contact c notes i j).board.newGates := by
  let H := contact c notes i j
  intro p b
  obtain ⟨k,m,rfl⟩:=List.mem_map.mp b
  obtain ⟨_,_,_,_,r,d⟩:=PortTwin.Masks.fresh ok m
  change Pair (c.desk.vacant+k) (H.board.active k).row at r
  change Pair (c.desk.vacant+k) (H.board.active k).col at d
  unfold Pair at r d
  exact ⟨(h.tail ((H.board.active k).col) (by omega)).1,
    (h.tail ((H.board.active k).row) (by omega)).2⟩

#print axioms Lane.valid
#print axioms Lane.idle
#print axioms Lane.free
#print axioms controlRoom
end PortStrips

