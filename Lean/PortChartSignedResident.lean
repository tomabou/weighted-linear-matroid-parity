import PortEpochLive
import PortChartSignedClocked

/-! A resident signed epoch drives a physical deadline. The same ordered
sample is returned to the pulse journal. Clock-only returns maintain the
whole resident representation, not only the computational table. -/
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
  {d : PortLedger.Record} {g : Live t sc u V x}

open StencilPort (header)

theorem Live.stalkSmall (b : Live t sc u V x) (k:Nat) (m:k∈b.X.book.cs) :
    bud b.X.book k<PortBill.physical u.n := by
  obtain ⟨r,c⟩:=b.ready.state.mounted.st.escrow.toNetwork.axes m
  unfold bud;split
  · exact b.axes c
  exact b.axes r

def Live.clock (b : Live t sc u V x) (l:Log F P) : Sample F P where
  s := l.rebind b.X.line.desk
  cap := b.X.cap
  R := PortRefresh.rows u.n b.X.line.desk
  C := PortRefresh.cols u.n b.X.line.desk
  rows := (SignedSweep.aligned b.view b.file.plan).1
  cols := (SignedSweep.aligned b.view b.file.plan).2
  sparse := b.ready.state.mounted.st.armed.ready.live.sparse

theorem Live.task (b : Live t sc u V x) (l:Log F P) :
    (b.clock l).shot.task=PortRefresh.task u.n b.X.line.desk b.X.cap := rfl

structure Arrival (b : Live t sc u V x) (y:Ctrl F P) (δ:Lex P) : Prop where
  event : RoundState.Trigger b.ready.state δ
  device : Pulse t u b.R x y b.s b.r b.X b.d b.ds b.num b.past δ

theorem Live.arrive (D : Job F P) (b : Live t D.sc D.u V x)
    (wide:128≤header t) (active:Tracked D.u b.X d)
    (closed:Closed b.X.line.desk.s.g b.X.line.desk.shelf.M) (busy:0<b.X.debt D.u) :
    ∃y δ,Runs D.sc D.u (ring t) x y (ringFee t D.u.n b.X) ∧ Arrival b y δ := by
  obtain ⟨y,q,r,evt,p⟩:=SignedSweep.ringRun D b.ready b.view b.file b.old wide
    (Cutoff.widthSmall b.ready active D.legal) b.signed closed busy
  exact ⟨y,q,r,evt,p⟩

theorem Arrival.cold (q:Arrival g y δ) (off:y.index 87=0) :
    RoundState.Advance g.ready.state δ :=
  g.ready.state.advance q.event ((q.device.outcome g.ready).2.2.2.1.mp off)

theorem Arrival.hot (q:Arrival g y δ) (live:y.index 87≠0) :
    y.index 87=1 ∧ g.X.cap=some (δ+δ) := by
  have read:=(q.device.outcome g.ready).2.2
  have cap:g.X.cap=some (δ+δ):=Classical.byContradiction (fun n=>live (read.2.1.mpr n))
  exact ⟨read.1.mpr cap,cap⟩

def Arrival.resident (q:Arrival g y δ) (off:y.index 87=0) (l:Log F P) :
    Live t sc u (put V (g.clock l).shot) y where
  R := g.R
  s := g.s
  r := g.r
  bid := g.bid
  X := g.X.shift δ
  d := g.d.bump δ
  ds := g.ds
  num := g.num
  past := g.past
  ready := ⟨(q.cold off).state,.inl (q.cold off).paid⟩
  view := g.view.bump δ
  file := (q.device.outcome g.ready).1
  signed := (q.device.outcome g.ready).2.1
  loc := q.device.locator g.loc
  locked := q.device.locked g.locked g.stalkSmall
  strips := q.device.strips g.strips
  flags := q.device.flags g.flags
  old := g.old
  prior := g.prior
  mirror := g.mirror.clock δ

theorem Arrival.residentExact (q:Arrival g y δ) (off:y.index 87=0) (l:Log F P) :
    (q.resident off l).X=g.X.shift δ ∧ (q.resident off l).s=g.s ∧
    (q.resident off l).d=g.d.bump δ ∧ Pages (q.resident off l).current :=
  ⟨rfl,rfl,rfl,(q.resident off l).pages⟩

#print axioms Live.stalkSmall
#print axioms Live.task
#print axioms Live.arrive
#print axioms Arrival.cold
#print axioms Arrival.hot
#print axioms Arrival.residentExact
end PortEpoch.Later
