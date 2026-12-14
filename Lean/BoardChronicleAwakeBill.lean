import BoardChronicleHandoff
import BoardChronicleSurge
import PortChartAwakeHandoff
import BoardChronicleMetered
import BoardChronicleAwakeReserve

/-! Clock-to-release boundary. Persist unallocated lanes through the
sweep, identify the selected descriptor in the actual price arena, and
bind the split to its one forced processor and single charged event. -/
namespace PortEpoch.Later
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical Word
open PortChart.Exit
open PortBill (physical)
open ForestLine.Executable (Desk)
open TensorBlocks (Table)
open PortRoster (Roster)
open PortPivot (Bid)
open PortPrefix (Book)
open FiveStore (Store)
open PortChart.Exit.RoundState.Rotor (Sheet Ready)
open PortChart.Exit.SignedSweep (populateVia populatedVia Flags)
open PortChart.Exit.Sweeper (Realized)
open PortOwnerView (View)
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {V : Book F P} {t : Table} {x : Ctrl F P}


open PortChart.Exit.SignedSweep (ring ringFee Pulse)
open PortChart.Exit.RoundState.Rotor (Tracked)
open PortOuterDebit (put)
open BoardCalendar (Sample Log)
open ParityGuard (Closed)
open ParityPrice (Lex)
open PortChart.Exit.Reopen (bud)
variable {y z : Ctrl F P} {δ : Lex P} {e : Store F} {D : Job F P}
  {d : PortLedger.Record} {g : Awake t sc u V x}

open StencilPort (header)
open PortChart.Exit.SignedSweep (Observed runView)
open PortCue (sweptBook)
open PortOwnerView (reshape)
variable {label : Nat→Nat}

open PortChart.Exit.Chronicle (Cash Tail Journal)
open PortPrefix (Extends size diff spent)
open RoundState.Rotor (Debit)
variable {l:Log F P} {pts:List (Sample F P)}

open PortChart.Exit.Chronicle (tileRequest dust AllChildren Finished)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (zeroCell priceAt)
open PortChart.Exit.Station (forgetKey)
open PortChart.Exit (Pocket)
open FiveStore (eval)
variable {t₀ b₀ k : Nat} {p : Pocket F P}
variable (q:AwakeToll g y z e δ)
include q
open PortChart.Exit.Chronicle (Surge Reserve)
variable {W : Book F P} {last:Ctrl F P} {E:PortLedger.Record}

theorem AwakeToll.noBreak (h:AwakeBooked g d label pts l) (legal:u.Legal) (off:y.index 87=0) :
    ∃tag,AwakeBooked (q.after l off) d tag (pts++[q.timer l]) ((q.timer l).s.tick δ) ∧
      Debit g.ready d (g.X.pre.shift δ) d (.pulse g.X) ∧
      Account u.n (q.post l) ∧ Extends V (q.post l) ∧ size V<size (q.post l) ∧
      (q.after l off).current.deficit=g.current.deficit := by
  obtain ⟨tag,jr,de,rest⟩:=q.journal h.toAwakeJournal legal off
  have r: (q.after l off).X=g.X.pre.shift δ:=rfl
  refine ⟨tag,⟨jr,?_⟩,de,rest⟩
  rw [r]
  exact h.reserve.advance de.strict (Nat.le_refl _) (Nat.le_add_right _ _)

theorem AwakeToll.metered (h:AwakeBooked g d label pts l) (hot:y.index 87≠0)
    (names:(q.timer l).s.FreePair t₀ b₀)
    (old:RoundState.Release (g.ready.before q.closed).state (q.timer l).s δ t₀ b₀ k p) :
    ∃E,dust E+(tileRequest u g.X.pre.line g.X.book g.X.routes g.X.pages k).units.length≤dust d ∧
      AllChildren g.X.book k d E ∧ Chronicle.AllSeats u g.X.book k d E ∧
      Finished sc u p (forgetKey (g.X.pre.shift δ).book k) t₀ b₀ d E ∧
      Debit g.ready d (g.ready.spent q.closed (q.timer l).s δ t₀ p) E (.expire g.X p) :=
  g.ready.metered h.active q.closed rfl (fun _=>names) q.hit.event (q.hit.hot hot).2 old

theorem AwakeToll.opened {credits:Nat} (h:AwakeBooked g d label pts l) (legal:u.Legal)
    (old:RoundState.Release (g.ready.before q.closed).state (q.timer l).s δ t₀ b₀ k p)
    (names:p.result.spent=true→(q.timer l).s.FreePair t₀ b₀)
    (limit:dust E+credits≤dust d)
    (de:Debit g.ready d (g.ready.spent q.closed (q.timer l).s δ t₀ p) E (.expire g.X p))
    (paid:Surge u.n credits d E V W)
    (outer:W.log.outer=(q.post l).log.outer)
    (f:Awake t sc u W last) (state:f.X=g.ready.spent q.closed (q.timer l).s δ t₀ p) :
    ∃tag,AwakeBooked f E tag (pts++[q.timer l]) p.result.log ∧
      Account u.n W ∧ Extends V W ∧ size V<size W ∧
      f.current.deficit=g.current.deficit := by
  have prev:Tail sc pts (q.timer l).s:=h.tail.advance (q.scan.adjust h.same)
  have axes:∀i∈(q.timer l).s.desk.shelf.axes,i<PortBill.physical u.n:=by
    change ∀i∈(Sweeper.sweep g.X.line).desk.shelf.axes,i<PortBill.physical u.n
    rw [q.scan.path.structural.2.2.2.1]
    exact fun _ m=>g.axes m
  have ne:∀t,(q.timer l).cap=some t→0≤t:=by
    intro t ht
    have:=q.reloaded.ready.state.capPositive _ ht
    grind
  have fire:(q.timer l).timed sc=some δ:=by
    rw [Sample.timed,ForestLine.Executable.Desk.order_eq (q.timer l).sparse
      (q.timer l).rows (q.timer l).cols]
    exact q.hit.event.timed
  obtain ⟨tag,active⟩:=de.next
  obtain ⟨rev,cov,uni⟩:=q.frozen h.toAwakeJournal
  have guard:=(old.rehead q.hit.event rfl names).2 ⟨rev,cov,uni⟩
  obtain ⟨supply,cash,trace,path,acct,ext,size,_⟩:=
    h.reserve.pulse h.cash h.jrn paid outer prev axes ne fire old.edits de.strict
      limit active legal ⟨f.s,f.prior⟩
  refine ⟨tag,⟨⟨?_,?_,trace,path,?_,?_,guard.cov,guard.uni⟩,?_⟩,acct,ext,size,?_⟩
  · rw [state];exact active
  · rw [state];exact cash
  · rw [state];rfl
  · rw [state];exact guard.rev
  · rw [state];exact supply
  change ParityDefect.defect f.X.line.desk.shelf.B (graph u) =
    ParityDefect.defect g.X.line.desk.shelf.B (graph u)
  rw [state,de.basis]

#print axioms AwakeToll.noBreak
#print axioms AwakeToll.metered
#print axioms AwakeToll.opened
end PortEpoch.Later
