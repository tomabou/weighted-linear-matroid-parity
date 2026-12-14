import PortChartAwakeAlias
import PortChartSignedDate
import PortOwnerAwakeTick
import PortChartSignedRing
import PortAwakeCutoffView
import PortChartGaugeRiseTransfer
import PortEpochAwake
import PortChartSignedToll
import PortAwakeProjectionChronicle
import PortChartSignedJournal
import PortEpochAwakeJournal
import PortMaskClean
import BoardChronicleTiles

/-! A capped physical arrival is either the earliest contact or the
maturing charge itself. A simultaneous arrival always matures the cut.
This bridge permits compact aliases for all live owner pointers. -/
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

open PortOwnerView (AwakeView)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (priceAt zeroCell)
open PortGauge.Trim.Yard.Files.Repair (Loaded Progress)
open PortShadow (Signed)
open PortSignedCap (beforeContact contactTime)
open ParityPrice (Lex)

variable {a₀ : Desk F P} {ms num past : Nat→Nat} {ds : Nat→Option Nat}
  {δ : Lex P} {D : Job F P}

theorem alignedAwake (view : AwakeView X.line.desk a₀ X.line.mark ds)
    (plan : Plan t u R x r a₀) :
    (PortRefresh.rows u.n X.line.desk).Perm X.line.desk.shelf.rows ∧
    (PortRefresh.cols u.n X.line.desk).Perm X.line.desk.shelf.cols := by
  unfold PortRefresh.rows PortRefresh.cols
  rw [←view.shelf]
  exact plan.perm

theorem markAwakeClock {a : Ready sc u X}
    (view : AwakeView X.line.desk a₀ X.line.mark ds)
    (plan : Plan t u R x r a₀)
    (evt : RoundState.Trigger a.state δ) (d : Cutoff.Decoded X.line.desk u.n X.cap x) :
    Marks X x δ := by
  have perm := alignedAwake view plan
  have exactTime := d.date _ (evt.ordered perm.1 perm.2).2
  refine ⟨exactTime,?_⟩
  unfold beforeContact
  rw [exactTime]
  change PortSignedCap.takeBefore X.cap _=true ↔ X.cap=some (δ+δ)
  cases h : X.cap with
  | none => simp [PortSignedCap.takeBefore]
  | some c =>
    have cmp : δ+δ≤c:=evt.first.2 c (.inl h)
    simp only [PortSignedCap.takeBefore,decide_eq_true_eq,Option.some.injEq]
    exact ⟨fun q=>Std.le_antisymm q cmp,fun e=>by rw [e];exact Std.le_refl _⟩

theorem Marks.awakeDate (m : Marks X x δ) (view : AwakeView X.line.desk a₀ X.line.mark ds)
    (net: Network u X.line.desk X.line.mark X.book) :
    if beforeContact x X.book a₀ ds then X.book.cap a₀ ds=some (δ+δ)
    else contactTime x=δ+δ := by
  unfold beforeContact
  rw [view.cap net]
  split
  · exact m.branch.mp (by assumption)
  exact m.actual

#print axioms alignedAwake
#print axioms markAwakeClock
#print axioms Marks.awakeDate
end PortChart.Exit.SignedSweep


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

open PortOwnerView (AwakeView)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (priceAt zeroCell)
open PortGauge.Trim.Yard.Files.Repair (Loaded Progress)
open PortShadow (Signed)
open PortSignedCap (beforeContact contactTime)
open ParityPrice (Lex)

variable {a₀ : Desk F P} {ms num past : Nat→Nat} {ds : Nat→Option Nat}
  {δ : Lex P} {D : Job F P}


open PortGauge.Trim.Yard.Files.Repair (preload advance)

structure AwakePulse (t : Table) (u : Input F P) (R : Nat) (x y : Ctrl F P)
    (s : Store F) (r : Roster) (X : Sheet F P) (d : Desk F P)
    (ds : Nat→Option Nat) (num past : Nat→Nat) (δ : Lex P) : Prop where
  view : AwakeView X.line.desk d X.line.mark ds
  seen : ∃b c,Loaded t u R x b s r X.book d ds num past ∧
    Cutoff.Shield t u R b c ∧ Cutoff.Decoded X.line.desk u.n X.cap c ∧
    Marks X c δ ∧ PortGauge.Trim.Yard.Files.Repair.Progress t u R c y s r X.book d ds num past δ

theorem awakeRingRun (D : Job F P) (a : Ready D.sc D.u X)
    (view : AwakeView X.line.desk a₀ X.line.mark ds)
    (file : PortGauge.Trim.Yard.Files.Repair.Ready t D.u R x s r X.book a₀ ds num past)
    (old : Realized X.line s) (wide : 128≤header t)
    (few : X.line.desk.shelf.axes.length≤4*(8*D.u.n))
    (signed : PortShadow.Signed D.u.n R x a₀ X.book)
    (closed : Closed X.line.desk.s.g X.line.desk.shelf.M)
    (busy : 0<X.debt D.u) :
    ∃y δ,Runs D.sc D.u (ring t) x y (ringFee t D.u.n X) ∧
      RoundState.Trigger a.state δ ∧ AwakePulse t D.u R x y s r X a₀ ds num past δ := by
  obtain ⟨δ,evt⟩:=a.state.choose busy closed
  have st:=a.state.mounted.st
  have net:=st.escrow.toNetwork
  have stored:=view.network net st.armed.ready.table
  obtain ⟨b,init,q⟩:=file.preloadRun D.sc wide stored
  have comparison : X.book.cap a₀ ds=X.cap:=view.cap net
  have key := q.pre
  rw [comparison] at key
  obtain ⟨c,seek,decoded,safe,fresh⟩:=Cutoff.seekAwakeView D a old q.ready view wide few key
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
  have marks:=markAwakeClock (a:=a) view fresh.plan evt decoded
  have priced:=safe.signed q.ready.plan (q.signed signed)
  obtain ⟨y,move,p⟩:=fresh.advanceRun D.sc wide stored (view.ports net st.ports)
    priced (marks.awakeDate view net)
  exact ⟨y,δ,(init.seq go).seq move,evt,view,b,c,q,safe,decoded,marks,p⟩

#print axioms awakeRingRun
end PortChart.Exit.SignedSweep


/-! A literal signed clock returns a physical branch word, the winning
descriptor reference where applicable, and the full signed shelf at the
new time. Bookkeeping does not relabel dormant or active block pointers. -/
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

open PortOwnerView (AwakeView)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (priceAt zeroCell)
open PortGauge.Trim.Yard.Files.Repair (Loaded Progress)
open PortShadow (Signed)
open PortSignedCap (beforeContact contactTime)
open ParityPrice (Lex)

variable {a₀ : Desk F P} {ms num past : Nat→Nat} {ds : Nat→Option Nat}
  {δ : Lex P} {D : Job F P}


open PortSeat (handle depot table Locator Locked)
open PortChart.Exit.Reopen (bud)
variable {routes : Nat→List Nat}

variable (p : AwakePulse t u R x y s r X a₀ ds num past δ)

include p
theorem AwakePulse.outcome (a : Ready sc u X) :
    PortGauge.Trim.Yard.Files.Repair.Ready t u R y s r (X.shift δ).book (a₀.bump δ) ds num past ∧
    PortShadow.Signed u.n R y (a₀.bump δ) (X.shift δ).book ∧
    (y.index 87=1 ↔ X.cap=some (δ+δ)) ∧ (y.index 87=0 ↔ X.cap≠some (δ+δ)) ∧
    ∀k, X.book.winner X.line.desk X.line.mark=some k →
      y.index (zeroCell R (PortBill.physical u.n))=priceAt (vault u.n R) num k ∧
      y.index (priceAt (vault u.n R) num k+2)=k := by
  obtain ⟨b,c,_,_,_,m,q⟩:=p.seen
  obtain ⟨f,sign,which,hot⟩:=p.view.advanced a.state.mounted.st.escrow.toNetwork q
  refine ⟨f,sign,?_,?_,hot⟩
  · rw [which,←m.branch]; split <;> rename_i hc <;> simp [hc]
  · unfold Ne;rw [which,←m.branch]; split <;> rename_i hc <;> simp [hc]

theorem AwakePulse.flags (h : Flags t u bid X.line x) : Flags t u bid (X.shift δ).line y := by
  obtain ⟨b,c,g,k,_,_,q⟩:=p.seen
  exact q.banks (k.banks g.ready.plan.arena (g.banks h))

theorem AwakePulse.saved (h : PortFreshBank.Stored t u x xs) : PortFreshBank.Stored t u y xs := by
  obtain ⟨b,c,g,k,_,_,q⟩:=p.seen
  exact q.saved (k.saved g.ready.plan.arena (g.saved h))

theorem AwakePulse.strips (h : PortStrips.Board t u R a₀ x) :
    PortStrips.Board t u R (a₀.bump δ) y := by
  obtain ⟨b,c,g,k,_,_,q⟩:=p.seen
  exact q.strips ((g.strips h).copy k.board)

theorem AwakePulse.locator (h : Locator x u.n R) : Locator y u.n R := by
  obtain ⟨b,c,g,k,_,_,q⟩:=p.seen
  have hz:=Nat.mul_le_mul_left (PortBill.physical u.n) g.ready.bank.space.nonzero
  rw [Nat.mul_comm (PortBill.physical u.n) 64] at hz
  exact q.locator ((g.locator h).transport fun i lo hi=>
    (k.parked i (.inr ⟨by unfold table at lo;omega,by unfold handle at hi;omega⟩)).1)

theorem AwakePulse.locked (h : Locked x u.n R X.book routes)
    (bounds : ∀k∈X.book.cs,bud X.book k<PortBill.physical u.n) :
    Locked y u.n R (X.shift δ).book routes := by
  obtain ⟨b,c,g,k,_,_,q⟩:=p.seen
  have hz:=Nat.mul_le_mul_left (PortBill.physical u.n) g.ready.bank.space.nonzero
  rw [Nat.mul_comm (PortBill.physical u.n) 64] at hz
  have old:=(g.locked h bounds).transfer (y:=c) bounds
    (fun i l h=>(k.parked i (.inr ⟨by unfold handle at l;omega,by unfold handle at h;omega⟩)).1)
    (fun i l h=>(k.parked i (.inr ⟨by unfold depot at l;omega,by unfold depot at h;omega⟩)).1)
  have z:=q.locked old bounds
  exact ⟨z.content,z.holds⟩

#print axioms AwakePulse.outcome
#print axioms AwakePulse.flags
#print axioms AwakePulse.saved
#print axioms AwakePulse.strips
#print axioms AwakePulse.locator
#print axioms AwakePulse.locked
end PortChart.Exit.SignedSweep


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
open PortChart.Exit.SignedSweep (populateViaAwake populatedViaAwake Flags)
open PortChart.Exit.Sweeper (Realized)
open PortOwnerView (AwakeView)
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {V : Book F P} {t : Table} {x : Ctrl F P}


open PortChart.Exit.SignedSweep (ring ringFee AwakePulse)
open PortChart.Exit.RoundState.Rotor (Tracked)
open PortOuterDebit (put)
open BoardCalendar (Sample Log)
open ParityGuard (Closed)
open ParityPrice (Lex)
open PortChart.Exit.Reopen (bud)
variable {y z : Ctrl F P} {δ : Lex P} {e : Store F} {D : Job F P}
  {d : PortLedger.Record} {g : Awake t sc u V x}

open StencilPort (header)

theorem Awake.stalkSmall (b : Awake t sc u V x) (k:Nat) (m:k∈b.X.book.cs) :
    bud b.X.book k<PortBill.physical u.n := by
  obtain ⟨r,c⟩:=b.ready.state.mounted.st.escrow.toNetwork.axes m
  unfold bud;split
  · exact b.axes c
  exact b.axes r

def Awake.clock (b : Awake t sc u V x) (l:Log F P) : Sample F P where
  s := l.rebind b.X.line.desk
  cap := b.X.cap
  R := PortRefresh.rows u.n b.X.line.desk
  C := PortRefresh.cols u.n b.X.line.desk
  rows := (SignedSweep.alignedAwake b.view b.file.plan).1
  cols := (SignedSweep.alignedAwake b.view b.file.plan).2
  sparse := b.ready.state.mounted.st.armed.ready.live.sparse

theorem Awake.task (b : Awake t sc u V x) (l:Log F P) :
    (b.clock l).shot.task=PortRefresh.task u.n b.X.line.desk b.X.cap := rfl

structure AwakeArrival (b : Awake t sc u V x) (y:Ctrl F P) (δ:Lex P) : Prop where
  event : RoundState.Trigger b.ready.state δ
  device : AwakePulse t u b.R x y b.s b.r b.X b.d b.ds b.num b.past δ

theorem Awake.arrive (D : Job F P) (b : Awake t D.sc D.u V x)
    (wide:128≤header t) (active:Tracked D.u b.X d)
    (closed:Closed b.X.line.desk.s.g b.X.line.desk.shelf.M) (busy:0<b.X.debt D.u) :
    ∃y δ,Runs D.sc D.u (ring t) x y (ringFee t D.u.n b.X) ∧ AwakeArrival b y δ := by
  obtain ⟨y,q,r,evt,p⟩:=SignedSweep.awakeRingRun D b.ready b.view b.file b.old wide
    (Cutoff.widthSmallAwake b.ready active D.legal) b.signed closed busy
  exact ⟨y,q,r,evt,p⟩

theorem AwakeArrival.cold (q:AwakeArrival g y δ) (off:y.index 87=0) :
    RoundState.Advance g.ready.state δ :=
  g.ready.state.advance q.event ((q.device.outcome g.ready).2.2.2.1.mp off)

theorem AwakeArrival.hot (q:AwakeArrival g y δ) (live:y.index 87≠0) :
    y.index 87=1 ∧ g.X.cap=some (δ+δ) := by
  have read:=(q.device.outcome g.ready).2.2
  have cap:g.X.cap=some (δ+δ):=Classical.byContradiction (fun n=>live (read.2.1.mpr n))
  exact ⟨read.1.mpr cap,cap⟩

def AwakeArrival.resident (q:AwakeArrival g y δ) (off:y.index 87=0) (l:Log F P) :
    Awake t sc u (put V (g.clock l).shot) y where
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

theorem AwakeArrival.residentExact (q:AwakeArrival g y δ) (off:y.index 87=0) (l:Log F P) :
    (q.resident off l).X=g.X.shift δ ∧ (q.resident off l).s=g.s ∧
    (q.resident off l).d=g.d.bump δ ∧ Pages (q.resident off l).current :=
  ⟨rfl,rfl,rfl,(q.resident off l).pages⟩

#print axioms Awake.stalkSmall
#print axioms Awake.task
#print axioms Awake.arrive
#print axioms AwakeArrival.cold
#print axioms AwakeArrival.hot
#print axioms AwakeArrival.residentExact
end PortEpoch.Later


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
open PortChart.Exit.SignedSweep (populateViaAwake populatedViaAwake Flags)
open PortChart.Exit.Sweeper (Realized)
open PortOwnerView (AwakeView)
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {V : Book F P} {t : Table} {x : Ctrl F P}


open PortChart.Exit.SignedSweep (ring ringFee AwakePulse)
open PortChart.Exit.RoundState.Rotor (Tracked)
open PortOuterDebit (put)
open BoardCalendar (Sample Log)
open ParityGuard (Closed)
open ParityPrice (Lex)
open PortChart.Exit.Reopen (bud)
variable {y z : Ctrl F P} {δ : Lex P} {e : Store F} {D : Job F P}
  {d : PortLedger.Record} {g : Awake t sc u V x}

open StencilPort (header)
open PortChart.Exit.SignedSweep (AwakeObserved runAwakeView)
open PortCue (sweptBook)
open PortOwnerView (reshape)
variable {label : Nat→Nat}

abbrev AwakeSeen (g : Awake t sc u V x) (z : Ctrl F P) (e:Store F) :=
  AwakeObserved sc t u g.R x z g.r g.s e V g.X.line g.X.book g.d g.ds

theorem AwakeSeen.strips (q : AwakeSeen g z e) :
    PortStrips.Board t u g.R (reshape g.X.pre.line.desk g.d) z := by
  have h:=g.strips
  have b:PortStrips.Board t u g.R g.X.line.desk x:=
    ⟨h.pos,by rw [←g.view.shelf];exact h.B,by rw [←g.view.shelf];exact h.D,
      by rw [←g.view.shelf];exact h.N,by rw [←g.view.shelf];exact h.E,h.rows,h.cols⟩
  have k:=AwakeObserved.strips q b
  exact ⟨k.pos,k.B,k.D,k.N,k.E,k.rows,k.cols⟩

def Awake.prepared (g : Awake t sc u V x)
    (c : Closed g.X.line.desk.s.g g.X.line.desk.shelf.M) (q : AwakeSeen g z e) :
    Awake t sc u (sweptBook u g.X.line V) z where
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
  strips := AwakeSeen.strips q
  flags := q.flags g.flags
  old := q.real
  prior := q.held
  mirror := g.mirror.scanned q.path

structure AwakeToll (g : Awake t sc u V x) (y z : Ctrl F P) (e:Store F) (δ:Lex P) : Prop where
  closed : Closed g.X.line.desk.s.g g.X.line.desk.shelf.M
  scan : AwakeSeen g z e
  hit : AwakeArrival (g.prepared closed scan) y δ

theorem Awake.toll (D : Job F P) (b : Awake t D.sc D.u V x)
    (wide:128≤header t) (active:Tracked D.u b.X d)
    (closed:Closed b.X.line.desk.s.g b.X.line.desk.shelf.M) (busy:0<b.X.debt D.u) :
    ∃y z e δ,Runs D.sc D.u (tollCmd t) x y (tollFee t D.u.n b.X) ∧ AwakeToll b y z e δ := by
  have calm:=b.ready.state.mounted.st.armed.ready.live.missed (b.ready.state.closedTests closed).1
  obtain ⟨z,e,prior,q⟩:=runAwakeView b.ready.state.mounted.st b.file.plan b.file.tags b.view wide calm
    b.prior b.old b.file.live
  obtain ⟨num,post⟩:=active
  have next:Tracked D.u b.X.pre d:=⟨num,post.sweep q.path⟩
  have debt:0<b.X.pre.debt D.u:=by
    simp only [Sheet.debt,Sheet.pre,q.path.structural.2.2.2.2.1]
    exact busy
  obtain ⟨y,δ,r,h⟩:=Awake.arrive D (b.prepared closed q) wide next (q.closed closed) debt
  exact ⟨y,z,e,δ,prior.seq r,closed,q,h⟩

#print axioms AwakeSeen.strips
#print axioms Awake.toll
end PortEpoch.Later


/-! The ordered physical timer writes to the charged outer journal. This
is the actual keeper used by the next epoch event, never a postulated
clock trace. -/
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
open PortChart.Exit.SignedSweep (populateViaAwake populatedViaAwake Flags)
open PortChart.Exit.Sweeper (Realized)
open PortOwnerView (AwakeView)
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {V : Book F P} {t : Table} {x : Ctrl F P}


open PortChart.Exit.SignedSweep (ring ringFee AwakePulse)
open PortChart.Exit.RoundState.Rotor (Tracked)
open PortOuterDebit (put)
open BoardCalendar (Sample Log)
open ParityGuard (Closed)
open ParityPrice (Lex)
open PortChart.Exit.Reopen (bud)
variable {y z : Ctrl F P} {δ : Lex P} {e : Store F} {D : Job F P}
  {d : PortLedger.Record} {g : Awake t sc u V x}

open StencilPort (header)
open PortChart.Exit.SignedSweep (AwakeObserved runAwakeView)
open PortCue (sweptBook)
open PortOwnerView (reshape)
variable {label : Nat→Nat}

open PortChart.Exit.Chronicle (Cash Tail Journal)
open PortPrefix (Extends size diff spent)
open RoundState.Rotor (Debit)
variable {l:Log F P} {pts:List (Sample F P)}

open PortBill (cost rent)
open PortResidual (tariff)
open PortDispatchLedger (kernel)
open PortDispatchSteps (total)
open RollKernel (Recipe)
open FiveBound (width)
variable {K fuel deg n extra : Nat} {a : Recipe .rect (2*K) (4*K+1)}

theorem chargeCappedAwake (hn:0<n) (hc:threshold a extra≤fuel) (deg:Nat)
    {X:Sheet F P} {b:PhaseMachine.Bill} {prep:Nat}
    (price:prep≤(StencilShearLoop.factor a.tab+600)*(b.scan*width n))
    (reads:PortBill.physical n+FiveScan.reads (PortRefresh.task n X.line.desk X.cap)≤b.scan) :
    prep + ringFee a.tab n X + 30000*PortBill.physical n + 64 ≤
      cost b (tariff a fuel deg n) := by
  have h₁ : PortScanTariff.price a.tab 1060≤PortAdaptive.factor (total a fuel) deg n :=
    Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans
      (Nat.le_max_right _ _) (Nat.le_max_left _ _)) (Nat.le_max_left _ _))
      (Nat.le_trans (Nat.le_max_left _ _) hc))
      (Nat.le_trans (show fuel≤total a fuel by unfold total;omega)
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))))
  have P := Nat.mul_le_mul_right (b.scan*width n) h₁
  have R := Nat.mul_le_mul_left (PortAdaptive.factor (total a fuel) deg n)
    (show b.scan*width n≤cost b (rent n (kernel a n)) by
      simp only [cost,PhaseMachine.Bill.price,rent];omega)
  rw [tariff,PortFuel.scale]
  refine Nat.le_trans ?_ (Nat.le_trans P R)
  let U:=PortScanTariff.unit a.tab
  have factor:StencilShearLoop.factor a.tab+600≤3*U:=by
    unfold U PortScanTariff.unit StencilPivotBuild.price StencilShearLoop.factor;omega
  have z:=Nat.le_trans price (Nat.mul_le_mul_right (b.scan*width n) factor)
  have lim:=Nat.mul_le_mul
    (show 330*PortBill.physical n+7*(FiveScan.reads (PortRefresh.task n X.line.desk X.cap)+1)
      ≤340*b.scan by unfold PortBill.physical at *;omega) (PortScanTariff.bound a.tab hn)
  change _ ≤340*b.scan*(U*width n) at lim
  rw [Nat.mul_mul_mul_comm] at lim
  have c:=Nat.mul_le_mul (show 1900≤U by unfold U PortScanTariff.unit StencilPivotBuild.price;omega)
    (Nat.le_mul_of_pos_right b.scan (FiveBound.width_pos hn))
  unfold ringFee Cutoff.seekFee
  change _≤(1060*U+1)*(b.scan*width n)
  rw [Nat.add_mul (1060*U),Nat.mul_assoc 1060]
  rw [Nat.mul_assoc 340] at lim
  rw [Nat.mul_assoc 3] at z
  have positive : 64≤PortBill.physical n:=by unfold PortBill.physical;omega
  omega

theorem cappedDebitAwake {W:Book F P} {b:BoardCalendar.Sample F P}
    {n:Nat} (p:Extends V W) :
    PortBill.physical n + FiveScan.reads b.shot.task ≤
      (diff (spent n (put W b.shot)) (spent n V)).scan := by
  have jobs : FiveBill.touches V.log.edits ≤ FiveBill.touches W.log.edits :=
    PortPrefix.sum_more _ p.edits
  have out : FiveScanCost.total V.log.outer ≤ FiveScanCost.total W.log.outer :=
    PortPrefix.sum_more _ p.outer
  have inn : FiveScanCost.total V.log.inner ≤ FiveScanCost.total W.log.inner :=
    PortPrefix.sum_more _ p.inner
  have count:=Nat.mul_le_mul_left (PortBill.physical n)
    (Nat.add_le_add p.outer.length_le p.inner.length_le)
  have qr:=p.reads.length_le
  have edits:=p.edits.length_le
  have lim:(spent n V).scan≤(spent n W).scan:=by
    simp only [spent,PortPrefix.tab,PortBill.invoice,PortBill.visits];omega
  have ac:=congrArg PhaseMachine.Bill.scan (PortOuterDebit.debit W b.shot n)
  change (spent n (put W b.shot)).scan-(spent n W).scan=
    PortBill.physical n + FiveScan.reads b.shot.task at ac
  simp only [diff]
  omega

variable (q:AwakeToll g y z e δ)

def AwakeToll.reloaded (q:AwakeToll g y z e δ) := g.prepared q.closed q.scan
def AwakeToll.timer (q:AwakeToll g y z e δ) (l:Log F P) := q.reloaded.clock l
def AwakeToll.post (q:AwakeToll g y z e δ) (l:Log F P) :=
  put (sweptBook u g.X.line V) (q.timer l).shot
def AwakeToll.after (q:AwakeToll g y z e δ) (l:Log F P) (off:y.index 87=0) :
    Awake t sc u (q.post l) y :=
  q.hit.resident off l

include q
theorem AwakeToll.frozen (h:AwakeJournal g d label pts l) :
    (q.timer l).s.Reversible q.reloaded.X.line.mark ∧
    (q.timer l).s.Covered ∧ (q.timer l).s.Uniform := by
  have rev:=h.re
  have cov:=h.cov
  have equ:=h.uniform
  unfold BoardCalendar.Log.Reversible at rev
  unfold BoardCalendar.Log.Covered at cov
  unfold BoardCalendar.Log.Uniform at equ
  rw [h.same] at rev cov equ
  have p:=q.scan.path.structural
  change (l.rebind (Sweeper.sweep g.X.line).desk).Reversible (Sweeper.sweep g.X.line).mark ∧
    (l.rebind (Sweeper.sweep g.X.line).desk).Covered ∧
    (l.rebind (Sweeper.sweep g.X.line).desk).Uniform
  unfold BoardCalendar.Log.Reversible BoardCalendar.Log.Covered BoardCalendar.Log.Uniform
  simp only [BoardCalendar.Log.rebind,p.1,p.2.1,p.2.2.2.1]
  exact ⟨rev,cov,equ⟩

theorem AwakeToll.journal (h:AwakeJournal g d label pts l) (legal:u.Legal)
    (off:y.index 87=0) :
    ∃tag,AwakeJournal (q.after l off) d tag (pts++[q.timer l]) ((q.timer l).s.tick δ) ∧
      Debit g.ready d (g.X.pre.shift δ) d (.pulse g.X) ∧
      Account u.n (q.post l) ∧ Extends V (q.post l) ∧ size V<size (q.post l) ∧
      (q.after l off).current.deficit=g.current.deficit := by
  have a:=q.scan.settle (clock:=q.timer l) g.ready h.active q.closed (q.hit.cold off)
    h.cash h.jrn h.tail h.same rfl rfl (fun i m=>g.axes m) legal
  obtain ⟨step,budget,jrn,last,paid,ext,more,_⟩:=a
  obtain ⟨tag,m⟩:=step.next
  obtain ⟨rev,cov,equ⟩:=q.frozen h
  refine ⟨tag,⟨m,budget,jrn,last,rfl,rev,cov,equ⟩,step,paid,ext,more,?_⟩
  change ParityDefect.defect (Sweeper.sweep g.X.line).desk.shelf.B (graph u) =
    ParityDefect.defect g.X.line.desk.shelf.B (graph u)
  rw [q.scan.path.structural.2.2.2.2.1]

theorem AwakeToll.funded (l:Log F P)
    (h:threshold a extra≤fuel) (deg:Nat) (same:t=a.tab) :
    tollFee t u.n g.X + 30000*PortBill.physical u.n + 64 ≤
      cost (diff (spent u.n (q.post l)) (spent u.n V)) (tariff a fuel deg u.n) := by
  subst t
  have full:=q.scan.plan.space.legal
  have pos:=Nat.lt_of_lt_of_le full.1 full.2
  have scan:=(PortCue.grows V (SignedSweep.calls u g.X.line)).1
  have ext:=(PortOuterDebit.more (sweptBook u g.X.line V) (q.timer l).shot).1
  have more:V.log.outer.length<(q.post l).log.outer.length:=by
    change _ < (V.log.outer++[(q.timer l).shot.task]).length
    simp
  have price:=q.scan.funded g.ready.state.mounted.st ext more
  exact chargeCappedAwake (X:=g.X.pre) pos h deg price
    (cappedDebitAwake (W:=sweptBook u g.X.line V) (b:=q.timer l) scan)

#print axioms chargeCappedAwake
#print axioms cappedDebitAwake
#print axioms AwakeToll.frozen
#print axioms AwakeToll.journal
#print axioms AwakeToll.funded
end PortEpoch.Later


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
open PortChart.Exit.SignedSweep (populateViaAwake populatedViaAwake Flags)
open PortChart.Exit.Sweeper (Realized)
open PortOwnerView (AwakeView)
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {V : Book F P} {t : Table} {x : Ctrl F P}


open PortChart.Exit.SignedSweep (ring ringFee AwakePulse)
open PortChart.Exit.RoundState.Rotor (Tracked)
open PortOuterDebit (put)
open BoardCalendar (Sample Log)
open ParityGuard (Closed)
open ParityPrice (Lex)
open PortChart.Exit.Reopen (bud)
variable {y z : Ctrl F P} {δ : Lex P} {e : Store F} {D : Job F P}
  {d : PortLedger.Record} {g : Awake t sc u V x}

open StencilPort (header)
open PortChart.Exit.SignedSweep (AwakeObserved runAwakeView)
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
theorem AwakeToll.result : y.result=x.result := by
  obtain ⟨b,c,h,safe,_,_,m⟩:=q.hit.device.seen
  obtain ⟨_,flow,cap⟩:=h.trace
  exact m.result.trans (safe.store.res.trans (cap.result.trans (flow.res.trans q.scan.result)))

theorem AwakeToll.hollow {L : List Nat} (prev:PortTwin.Hollow L (eval g.s)) :
    PortTwin.Hollow L (eval e) :=
  prev.play q.scan.plays

theorem AwakeToll.freshBeyond {K:Nat} (prev:∀i,K≤i→StencilClipSpec.fresh (eval g.s) i i) :
    ∀i,K≤i→StencilClipSpec.fresh (eval e) i i := by
  have old:PortTwin.Hollow (List.range K) (eval g.s) :=
    fun i no=>prev i (Nat.le_of_not_lt (fun lt=>no (List.mem_range.mpr lt)))
  exact fun i hi=>q.hollow old i (fun m=>Nat.not_lt_of_le hi (List.mem_range.mp m))

theorem AwakeToll.preserve (l:Log F P) (off:y.index 87=0)
    (prev:∀i,g.X.line.desk.vacant≤i→StencilClipSpec.fresh (eval g.s) i i) :
    ∀i,(q.after l off).X.line.desk.vacant≤i→StencilClipSpec.fresh (eval (q.after l off).s) i i := by
  change ∀i,(Sweeper.sweep g.X.line).desk.vacant≤i→StencilClipSpec.fresh (eval e) i i
  unfold ForestLine.Executable.Desk.vacant
  rw [q.scan.path.structural.2.2.2.1]
  exact q.freshBeyond prev

theorem AwakeToll.disclose (hot:y.index 87≠0) (names:(q.timer l).s.FreePair t₀ b₀) :
    ∃k p, RoundState.Release (g.ready.before q.closed).state (q.timer l).s δ t₀ b₀ k p ∧
      y.index 87=1 ∧ y.index (zeroCell g.R (PortBill.physical u.n))=
        priceAt (vault u.n g.R) g.num k ∧ y.index (priceAt (vault u.n g.R) g.num k+2)=k := by
  have evt:=q.hit.event
  obtain ⟨test,cap⟩:=q.hit.hot hot
  obtain ⟨j,h,old⟩:=(g.ready.before q.closed).state.releaseFresh rfl
    evt.closed evt.timed evt.pos cap names
  exact ⟨j,h,old,test,(q.hit.device.outcome q.reloaded.ready).2.2.2.2 _ old.selected⟩

theorem AwakeToll.billed (h:AwakeJournal g d label pts l) (hot:y.index 87≠0)
    (names:(q.timer l).s.FreePair t₀ b₀)
    (old:RoundState.Release (g.ready.before q.closed).state (q.timer l).s δ t₀ b₀ k p) :
    ∃E,dust E+(tileRequest u g.X.pre.line g.X.book g.X.routes g.X.pages k).units.length≤dust d ∧
      AllChildren g.X.book k d E ∧
      Finished sc u p (forgetKey (g.X.pre.shift δ).book k) t₀ b₀ d E ∧
      Debit g.ready d (g.ready.spent q.closed (q.timer l).s δ t₀ p) E (.expire g.X p) :=
  g.ready.entire h.active q.closed rfl (fun _=>names) q.hit.event (q.hit.hot hot).2 old

#print axioms AwakeToll.result
#print axioms AwakeToll.hollow
#print axioms AwakeToll.freshBeyond
#print axioms AwakeToll.preserve
#print axioms AwakeToll.disclose
#print axioms AwakeToll.billed
end PortEpoch.Later
