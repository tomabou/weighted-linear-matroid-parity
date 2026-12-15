import BoardFreshen
/-!
# Paid clock plus refresh, calibrated on the actual final state

The auxiliary preimage of the *post*-refresh dual only enters local
proofs that inspect both sides of a clock. The real execution starts
on the original desk, ticks once and refreshes downwards, with exact
track of all rank and name bits.
-/
namespace PortChart.Exit.Station
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine BoardCalendar
open RebuildMove (bud tip)
open ForestLine (Touch)
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
  {i j k g r e p t d : Nat} {l : Log F P} {δ : Lex P}
  (h : Station sc u s w)
include h

variable [Std.IsLinearOrder P] [OrderedAdd P]

theorem paidRefresh (same : l.desk=s.desk) (cab : Cabinet s w)
    (vault : Reserve s.desk s.mark w) (prior : Ceiling s.desk w)
    (closed : Closed s.desk.s.g s.desk.shelf.M)
    (timed : s.desk.timed (w.cap s.desk s.mark) sc=some δ) (pos : 0<δ)
    (mk : k∈w.cs) (pay : w.falling s.desk s.mark k = true)
    (price : w.q k + w.q k = δ + δ) :
    let next := h.advance closed timed pos
    let D := bud h.board.w k
    let z := next.board
    let old := l.before z δ
    ParentReady z k ∧ Adjust sc (l.tick δ) (old.tick δ) ∧
      (old.tick δ).desk = next.freshen.desk ∧
      Calibration old z k (father s.desk D) (s.desk.s.entry D) mk sc δ := by
  let next := h.advance closed timed pos
  have after : (l.tick δ).desk = (s.shift δ).desk := congrArg (fun a : Desk F P => a.bump δ) same
  have step := cab.shift δ
  have stop := Books.zeroAt h.escrow.toNetwork mk pay price
  have oldLive : l.desk.LiveState sc := same.symm ▸ h.armed.ready.live
  have nowLive : (l.tick δ).desk.LiveState sc := after.symm ▸ next.armed.ready.live
  have n := h.negative mk pay cab same
  have edge := next.exposure after
  have back := Log.earlierEq edge
  have ident : (l.before next.board δ).tick δ = (l.tick δ).recolor (BoardHeight.h next.board) :=
    Log.tickBack
  have current : ((l.before next.board δ).tick δ).desk.LiveState sc := by
    rw [ident];exact edge.live nowLive
  have ready := next.locked mk pay step (vault.ticked δ)
  have lowered := next.lowered after
    (prior.ticked h.escrow.toNetwork h.ports h.armed.ready.live.book (Std.le_of_lt pos))
  have real := next.freshSame after
  rw [←ident] at lowered real
  refine ⟨ready,lowered,real,back.live oldLive,current,pos,?_,?_,next.boardValid,
    next.border step mk stop,?_,?_,?_⟩
  · have x := next.chart after
    exact ⟨x.axes,x.matrix,x.dummies,x.extras⟩
  · obtain ⟨node,flag⟩ := n.back
    exact ⟨⟨n.top,n.block,n.single⟩,⟨node,back.reverse oldLive.book flag⟩,
      n.pa,n.entrance,n.inside,n.wall⟩
  · change (ends (graph u)).Perm (l.desk.shelf.B ++ l.desk.shelf.N)
    rw [same];exact h.armed.ready.table.part
  · rw [Log.tickBack]
    exact ⟨fun _ _ => rfl,fun _ _ _ _ => rfl⟩
  intro i _ _
  rw [Log.tickBack]; rfl

#print axioms paidRefresh
end PortChart.Exit.Station
