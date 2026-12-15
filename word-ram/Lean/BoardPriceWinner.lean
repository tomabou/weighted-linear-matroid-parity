import BoardCalibration
import BoardTrueJourney
/-!
# A selected physical cap has a calibrated pre/post chart

All hypotheses are on the original chronological state, scan output
and local geometry. In particular, no global 'all heights agree'
condition and no independently presented negative witness are required.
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

theorem exposure (same : l.desk = s.desk) : l.Agrees (BoardHeight.h h.board) := by
  constructor
  · intro i cand
    rw [same] at cand ⊢
    exact (h.escrow.ledger.prices _ cand).symm
  intro i j diff edge
  rw [same] at diff edge ⊢
  rcases h.shield.openEdges i j edge diff with cand|idle
  · exact (h.escrow.ledger.prices _ cand).symm
  have mi := (Shelf.places h.armed.ready.live.sparse edge).1
  exact (h.escrow.passive _ mi idle).symm

theorem reservedPrice (mk : k∈w.cs) (pay : w.falling s.desk s.mark k = true)
    (prior : TrueRate s.desk s.mark w) (axis : i∈s.desk.shelf.axes)
    (same : s.desk.s.g.block i = s.desk.s.g.block (bud h.board.w k)) :
    BoardHeight.h h.board i = s.desk.s.g.h i := by
  have flag := h.flag mk pay
  exact (prior i axis _ (same.symm ▸ flag.1) (by rw [flag.2];decide)).1.symm

variable [Std.IsLinearOrder P] [OrderedAdd P]

theorem calibrated (same : l.desk = s.desk) (cab : Cabinet s w)
    (vault : Reserve s.desk s.mark w) (prior : TrueRate s.desk s.mark w)
    (closed : Closed s.desk.s.g s.desk.shelf.M)
    (timed : s.desk.timed (w.cap s.desk s.mark) sc=some δ) (pos : 0<δ)
    (mk : k∈w.cs) (pay : w.falling s.desk s.mark k = true)
    (price : w.q k + w.q k = δ + δ) :
    let fresh := h.advance closed timed pos
    let D := bud h.board.w k
    let z := fresh.board
    ParentReady z k ∧ Calibration l z k (father s.desk D) (s.desk.s.entry D) mk sc δ := by
  have next := h.advance closed timed pos
  have after : (l.tick δ).desk = (s.shift δ).desk := congrArg (fun a : Desk F P => a.bump δ) same
  have step := cab.shift δ
  have stop := Books.zeroAt h.escrow.toNetwork mk pay price
  have oldLive : l.desk.LiveState sc := same.symm ▸ h.armed.ready.live
  have nowLive : (l.tick δ).desk.LiveState sc := after.symm ▸ next.armed.ready.live
  have n := h.negative mk pay cab same
  refine ⟨next.locked mk pay step (vault.ticked δ),oldLive,nowLive,pos,?_,
    ⟨⟨n.top,n.block,n.single⟩,n.back,n.pa,n.entrance,n.inside,n.wall⟩,next.boardValid,next.border step mk stop,?_,next.exposure after,?_⟩
  · have x := next.chart after
    exact ⟨x.axes,x.matrix,x.dummies,x.extras⟩
  · rw [same];exact h.armed.ready.table.part
  intro i mi eq
  rw [same] at mi eq
  rw [after]
  exact next.reservedPrice mk pay (prior.ticked h.escrow.toNetwork h.ports δ) mi eq

theorem winner (same : l.desk = s.desk) (cab : Cabinet s w)
    (vault : Reserve s.desk s.mark w) (prior : TrueRate s.desk s.mark w)
    (closed : Closed s.desk.s.g s.desk.shelf.M)
    (timed : s.desk.timed (w.cap s.desk s.mark) sc=some δ) (pos : 0<δ)
    (paid : w.cap s.desk s.mark = some (δ+δ)) :
    let z := (h.advance closed timed pos).board
    ∃ k, w.winner s.desk s.mark=some k ∧ ∃ mk : k ∈ w.cs, ParentReady z k ∧
      Calibration l z k (father s.desk (bud h.board.w k)) (s.desk.s.entry (bud h.board.w k))
        mk sc δ := by
  obtain ⟨k,selected,m,pay,price⟩ := Books.capRead paid
  exact ⟨k,selected,m,h.calibrated same cab vault prior closed timed pos m pay price⟩

#print axioms exposure
#print axioms calibrated
#print axioms winner
end PortChart.Exit.Station
