import PortChartSignedResident
import PortProjectionChronicle

/-! Full resident path before every noninitial clock. A DFS pass through
all active axes precedes the guarded range query and the signed update. -/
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
open PortChart.Exit.SignedSweep (Observed runView)
open PortCue (sweptBook)
open PortOwnerView (reshape)
variable {label : Nat→Nat}

abbrev Seen (g : Live t sc u V x) (z : Ctrl F P) (e:Store F) :=
  Observed sc t u g.R x z g.r g.s e V g.X.line g.X.book g.d g.ds

theorem Seen.strips (q : Seen g z e) :
    PortStrips.Board t u g.R (reshape g.X.pre.line.desk g.d) z := by
  have h:=g.strips
  have b:PortStrips.Board t u g.R g.X.line.desk x:=
    ⟨h.pos,by rw [←g.view.shelf];exact h.B,by rw [←g.view.shelf];exact h.D,
      by rw [←g.view.shelf];exact h.N,by rw [←g.view.shelf];exact h.E,h.rows,h.cols⟩
  have k:=Observed.strips q b
  exact ⟨k.pos,k.B,k.D,k.N,k.E,k.rows,k.cols⟩

def Live.prepared (g : Live t sc u V x)
    (c : Closed g.X.line.desk.s.g g.X.line.desk.shelf.M) (q : Seen g z e) :
    Live t sc u (sweptBook u g.X.line V) z where
  R := g.R
  s := e
  r := g.r
  bid := g.bid
  X := g.X.pre
  d := reshape g.X.pre.line.desk g.d
  ds := g.ds
  num := g.num
  past := g.past
  ready := g.ready.before c
  view := q.view
  file := q.ready g.file
  signed := q.flat g.signed
  loc := q.locator g.loc
  locked := q.locked g.locked g.stalkSmall
  strips := Seen.strips q
  flags := q.flags g.flags
  old := q.real
  prior := q.held
  mirror := g.mirror.scanned q.path

def tollCmd (t : Table) := PortScrub.cmd t ;;ₚ ring t
def tollFee (t : Table) (n:Nat) (X:Sheet F P) :=
  SignedSweep.fee t n X.line + ringFee t n X.pre

structure Toll (g : Live t sc u V x) (y z : Ctrl F P) (e:Store F) (δ:Lex P) : Prop where
  closed : Closed g.X.line.desk.s.g g.X.line.desk.shelf.M
  scan : Seen g z e
  hit : Arrival (g.prepared closed scan) y δ

theorem Live.toll (D : Job F P) (b : Live t D.sc D.u V x)
    (wide:128≤header t) (active:Tracked D.u b.X d)
    (closed:Closed b.X.line.desk.s.g b.X.line.desk.shelf.M) (busy:0<b.X.debt D.u) :
    ∃y z e δ,Runs D.sc D.u (tollCmd t) x y (tollFee t D.u.n b.X) ∧ Toll b y z e δ := by
  have calm:=b.ready.state.mounted.st.armed.ready.live.missed (b.ready.state.closedTests closed).1
  obtain ⟨z,e,prior,q⟩:=runView b.ready.state.mounted.st b.file.plan b.file.tags b.view wide calm
    b.prior b.old b.file.live
  obtain ⟨num,post⟩:=active
  have next:Tracked D.u b.X.pre d:=⟨num,post.sweep q.path⟩
  have debt:0<b.X.pre.debt D.u:=by
    simp only [Sheet.debt,Sheet.pre,q.path.structural.2.2.2.2.1]
    exact busy
  obtain ⟨y,δ,r,h⟩:=Live.arrive D (b.prepared closed q) wide next (q.closed closed) debt
  exact ⟨y,z,e,δ,prior.seq r,closed,q,h⟩

#print axioms Seen.strips
#print axioms Live.toll
end PortEpoch.Later
