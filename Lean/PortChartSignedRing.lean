import PortChartSignedDate
import PortCutoffView
import PortChartGaugeRiseTransfer

/-! Executable signed clock, including the empty and equal-deadline cases.
The fork predicate is obtained from a physical read, not supplied by the
proof of cap existence. Price data are retained across the second rearm. -/
namespace PortChart.Exit.SignedSweep
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Frontline Desk)
open PortRoster (Roster)
open PortScanArena (mark Arena)
open PortClip (Tags Live)
open PortRefresh (Plan)
open PortScrub (Sorted Surround Written)
open Sweeper (Pass Within Plays Cue deck order sweep Realized doneOnce)
open Sweeper.Driver (price)
open FiveStore (Store)
open BoardCalendar (History Log)
open PortCue (sweptBook)
open PortPivotBook (held)
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {t : Table} {x y z : Ctrl F P} {R : Nat}
  {f g : Frontline F P} {w : Books P} {s e : Store F} {r : Roster}
  {V : PortPrefix.Book F P} {d : PortLedger.Record} {l : Log F P}
  {ds : List Cue} {xs : List Nat}

open PortBatchArchive (Banks)
open PortEpoch (Survey Pages)
open PortPivot (Bid)
open ParityGuard (Closed)
open RoundState.Rotor (Ready Sheet)
variable {X : Sheet F P} {bid : Bid}

open PortOwnerView (View)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (priceAt zeroCell)
open PortGauge.Trim.Yard.Files.Repair (Loaded Progress)
open PortShadow (Signed)
open PortSignedCap (beforeContact contactTime)
open ParityPrice (Lex)

variable {a₀ : Desk F P} {ms num past : Nat→Nat} {ds : Nat→Option Nat}
  {δ : Lex P} {D : Job F P}


open PortGauge.Trim.Yard.Files.Repair (preload advance)

def ring (t : Table) :=
  (preload t ;;ₚ fork (.le 78 79) (Cutoff.seek t false) (Cutoff.seek t true)) ;;ₚ PortGauge.Trim.Yard.Files.Repair.advance t

def ringFee (t : Table) (n : Nat) (X : Sheet F P) :=
  (1800*PortBill.physical n+(Cutoff.seekFee t n X.line.desk X.cap+2))+2800*PortBill.physical n

structure Pulse (t : Table) (u : Input F P) (R : Nat) (x y : Ctrl F P)
    (s : Store F) (r : Roster) (X : Sheet F P) (d : Desk F P)
    (ds : Nat→Option Nat) (num past : Nat→Nat) (δ : Lex P) : Prop where
  view : View X.line.desk d X.line.mark ds
  seen : ∃b c,Loaded t u R x b s r X.book d ds num past ∧
    Cutoff.Shield t u R b c ∧ Cutoff.Decoded X.line.desk u.n X.cap c ∧
    Marks X c δ ∧ PortGauge.Trim.Yard.Files.Repair.Progress t u R c y s r X.book d ds num past δ

theorem ringRun (D : Job F P) (a : Ready D.sc D.u X)
    (view : View X.line.desk a₀ X.line.mark ds)
    (file : PortGauge.Trim.Yard.Files.Repair.Ready t D.u R x s r X.book a₀ ds num past)
    (old : Realized X.line s) (wide : 128≤header t)
    (few : X.line.desk.shelf.axes.length≤4*(8*D.u.n))
    (signed : PortShadow.Signed D.u.n R x a₀ X.book)
    (closed : Closed X.line.desk.s.g X.line.desk.shelf.M)
    (busy : 0<X.debt D.u) :
    ∃y δ,Runs D.sc D.u (ring t) x y (ringFee t D.u.n X) ∧
      RoundState.Trigger a.state δ ∧ Pulse t D.u R x y s r X a₀ ds num past δ := by
  obtain ⟨δ,evt⟩:=a.state.choose busy closed
  have st:=a.state.mounted.st
  have net:=st.escrow.toNetwork
  have stored:=view.network net st.armed.ready.table
  obtain ⟨b,init,q⟩:=file.preloadRun D.sc wide stored
  have comparison : X.book.cap a₀ ds=X.cap:=view.cap net
  have key := q.pre
  rw [comparison] at key
  obtain ⟨c,seek,decoded,safe,fresh⟩:=Cutoff.seekView D a old q.ready view wide few key
  have testCap:=q.branch
  rw [comparison] at testCap
  have go : Runs D.sc D.u (fork (.le 78 79) (Cutoff.seek t false) (Cutoff.seek t true))
      b c (Cutoff.seekFee t D.u.n X.line.desk X.cap+2) := by
    cases eq : X.cap with
    | none =>
      rw [eq] at seek
      exact (Runs.yes (testCap.mpr eq) seek _).mono (by omega)
    | some m =>
      rw [eq] at seek
      have no : ¬test b (.le 78 79):=fun h=>by have f:=testCap.mp h; rw [eq] at f; cases f
      exact (Runs.no no seek _).mono (by omega)
  have marks:=markClock (a:=a) view fresh.plan evt decoded
  have priced:=safe.signed q.ready.plan (q.signed signed)
  obtain ⟨y,move,p⟩:=fresh.advanceRun D.sc wide stored (view.ports net st.ports)
    priced (marks.date view net)
  exact ⟨y,δ,(init.seq go).seq move,evt,view,b,c,q,safe,decoded,marks,p⟩

#print axioms ringRun
end PortChart.Exit.SignedSweep
