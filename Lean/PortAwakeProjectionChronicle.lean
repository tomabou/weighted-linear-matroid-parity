import PortAwakeProjectionSurvey
import PortChartSignedScrub
import PortChartRoundEvent
import BoardChroniclePulse
namespace PortChart.Exit.SignedSweep
open ParityPrice Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical lines)
open TensorBlocks (Table)
open ForestLine.Executable (Frontline)
open PortRoster (Roster)
open Sweeper (Pass Within Plays Cue deck order sweep Realized)
open FiveStore (Store)
open BoardCalendar (History Adjust Log Sample)
open PortCue (sweptBook)
open PortOuterDebit (put)
open Chronicle (Tail Cash Active Journal)
open PortEpoch (Account)
open PortPrefix (size Extends)
open RoundState.Rotor (Sheet Ready Debit Bill)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {t : Table} {x y : Ctrl F P} {R : Nat}
  {s e : Store F} {r : Roster} {V : PortPrefix.Book F P} {D : PortLedger.Record}
  {l : Log F P} {X : Sheet F P} {clock:Sample F P} {pts:List (Sample F P)}
  {label:Nat→Nat} {δ:Lex P}

variable {panel : ForestLine.Executable.Desk F P} {ms : Nat→Option Nat}

theorem AwakeObserved.settle (q:AwakeObserved sc t u R x y r s e V X.line X.book panel ms)
    (a:Ready sc u X) (post:Active u X.line X.book D label)
    (closed:ParityGuard.Closed X.line.desk.s.g X.line.desk.shelf.M)
    (pay:RoundState.Advance (a.before closed).state δ)
    (prior:Cash u D (X.valRank u D) V) (jrn:Journal sc u V pts)
    (prev:Tail sc pts l) (same:l.desk=X.line.desk)
    (logs:clock.s=l.rebind X.pre.line.desk) (limit:clock.cap=X.pre.cap)
    (area:Within (PortBill.physical u.n) X.line) (legal:u.Legal) :
    let U:=put (sweptBook u X.line V) clock.shot
    Debit a D (X.pre.shift δ) D (.pulse X) ∧
    Cash u D ((X.pre.shift δ).valRank u D) U ∧ Journal sc u U (pts++[clock]) ∧
    Tail sc (pts++[clock]) (clock.s.tick δ) ∧
    Account u.n U ∧ Extends V U ∧ PortPrefix.size V<PortPrefix.size U ∧
    FiveStoreBudget.adds U.log.edits≤111*lines u.m u.n+4 := by
  have de:=a.moved post closed pay
  have prev':Tail sc pts clock.s:=by rw [logs];exact prev.advance (q.adjust same)
  have axes:∀i∈clock.s.desk.shelf.axes,i<PortBill.physical u.n:=by
    rw [logs]
    change ∀i∈(Sweeper.sweep X.line).desk.shelf.axes,i<PortBill.physical u.n
    rw [q.path.structural.2.2.2.1]
    exact area
  have ne:∀t,clock.cap=some t→0≤t:=by
    rw [limit]
    intro t ht;have :=(a.before closed).state.capPositive _ ht;grind
  have go:clock.timed sc=some δ:=by
    rw [Sample.timed,ForestLine.Executable.Desk.order_eq clock.sparse clock.rows clock.cols,limit,logs]
    exact pay.event.timed
  obtain ⟨_,active⟩:=de.next
  exact ⟨de,prior.pulse jrn (q.action D) rfl prev' axes ne go (.edits (.same _)) de.strict
    active legal ⟨e,q.held⟩⟩



#print axioms AwakeObserved.settle

end PortChart.Exit.SignedSweep
