import PortOrderProbe
import PortRisenCalendar
/-! The second pending clock and its physical stock are issued against
the actual first discovery. The second receipt has synthetic cap zero
only on immediate contacts; only empty probes use the strict clock. -/
namespace PortOrder
open Lean.Grind ParityCode ParityMachine
open PortChart hiding key read physical
open PortChart.Replay (hop hopRun jumped)
open PortPivot (phase2 lead trail)
open PortBill (physical)
open PortLaunch.Records (base ptr)
open TensorBlocks (Table)
open StencilPort (header)
open PortScanArena (Arena)
open ParityPriceDigits (count)
open PortRoster (Slot)
open ParityGuard (Role)
open ForestLine.Executable (Desk)
open FiveScanIndex (Tree items depth)
open PortRecordBank (Trees)
open PortScanTariff (packet)
open PortZero (lanes audience root)
set_option maxHeartbeats 2200000
set_option maxRecDepth 6700
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
    {i j k l n m h b d s p q N R : Nat}

open PortChart.Replay (Untouched)
open PortFreshBank (Space)
open PortRole (bank Words)
open PortClockShift (code)
open PortRecordBank (top)

open PeelArray (Block)
variable {xs ys : List Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P} {D : Job F P} {a : Desk F P} {trees : Trees}

open PortController (span)
variable {row : Bool} {φ : Role}

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

open PortRole (Plan task)
open PortScanArena (Protected)
open PortRecordStart (Banks Payload)
open PortZero (Queue Market Hold)

open PortLaunch (orderedR orderedC canonicalAxes)
open PortRecordBank (start)
open PortDeadlineMerge (key)
open PortZero (Account Encoding)
open BoardCalendar (Sample)
open FiveStore (Store eval)
open StencilRelink (Buffer)
open FiveBound (width)
open StencilStartup (directory)
variable [DecidableEq P] {s : Store F}

open PortRole (Primed afterDesk)
open PortDiscoveryWake (Lit)
open ParityRectRun
open PortPrimePC (Landed)
open ParityPrice (Lex)
open PortScanArena (mark)
variable {price : Cmd} {orig : Ctrl F P} {prior : PortRosterBootPC.Ready t price D orig}
  {δ : Lex P}
open PortClip (risingDesk risingBook born purse Circuit pending)
open PortRisenCalendar (Second)
open PortScanRecovered (labels roster pool)
open PortOuterDebit (put)
open PortZeroBill (log)
open PortChart.Exit.Sweeper (Clear)
open PortZero (post)

def cap (a : Desk F P) : Option (Lex P) :=
  if post a=none then none else some 0

def sheet (h : Observed prior δ x i j trees) : Sample F P :=
  ⟨risingDesk prior δ i j,cap (afterDesk prior δ i j),orderedR D,orderedC D,
    by change (orderedR D).Perm (afterDesk prior δ i j).shelf.rows
       rw [(current prior δ i j).rows];exact (canonicalAxes D).2.1,
    by change (orderedC D).Perm (afterDesk prior δ i j).shelf.cols
       rw [(current prior δ i j).cols];exact (canonicalAxes D).2.2,
    h.circuit.session.armed.ready.live.sparse⟩

theorem Observed.second (h : Observed prior δ x i j trees) :
    Second prior δ i j (sheet h) := by
  obtain ⟨_,⟨_,c,r⟩,_⟩:=h.origin
  exact PortRisenCalendar.prepare c r (sheet h).cap (sheet h).R (sheet h).C
    (sheet h).rows (sheet h).cols

theorem Observed.clear (h : Observed prior δ x i j trees) : Clear ((born prior δ).rising i j) := by
  obtain ⟨_,⟨_,_,r⟩,_⟩:=h.origin
  exact r.clear

abbrev ledger (h : Observed prior δ x i j trees) := put (log prior) (sheet h).shot

abbrev Next (h : Observed prior δ x i j trees) (y : Ctrl F P) :=
  Circuit t D.u (orig.index 2) D.d (labels D) (ledger h) (PortScanRecovered.start D)
    y (roster D) (risingDesk prior δ i j) (pool orig t D) (risingBook prior δ j) D.sc
    (PortPivot.normalized D.u) D.u.rows
    (ParityBud.ends (SinglePortStart.ordinary D.u ++ SinglePortStart.units D.u))
    ((born prior δ).rising i j) (purse prior δ) (pending D.u (risingBook prior δ j))

theorem Observed.fresh (h : Observed prior δ x i j trees) : Next h x := by
  have c := h.circuit
  have a := c.prepared
  have r := a.resident
  have g := h.second
  have data := g.stock
  have loaded := a.loaded
  refine ⟨⟨⟨r.banks,r.buffer,r.old,r.empty,r.layout,r.data,r.all⟩,⟨loaded.space,loaded.stored,
    data⟩,a.meter,a.matrix⟩,⟨c.session.desk,c.session.armed,⟨loaded.space,loaded.stored,data⟩,
    c.session.meter,c.session.cover,c.session.reverse⟩,
    c.arena,c.owners,c.tags,c.complete,c.zero,c.names,c.phase,g.schedule⟩

theorem Observed.now (h : Observed prior δ x i j trees)
    (fire : post (afterDesk prior δ i j)≠none) : (sheet h).timed D.sc=some 0 := by
  rw [Sample.timed,ForestLine.Executable.Desk.order_eq
    (sheet h).sparse (sheet h).rows (sheet h).cols]
  have eq : (sheet h).cap=some 0 := by simp [sheet,cap,fire]
  rw [eq]
  exact PortChart.Exit.Sweeper.zeroClock (sheet h).sparse D.sc

theorem Observed.silent (h : Observed prior δ x i j trees)
    (noneNow : post (afterDesk prior δ i j)=none) :
    let a := afterDesk prior δ i j
    ParityGuard.Closed a.s.g a.shelf.M ∧ (sheet h).shot.task=task D a ∧
      (sheet h).timed D.sc=a.timed ((purse prior δ).cap a ((born prior δ).rising i j).mark) D.sc := by
  intro a
  have cl : a.meet=none ∧ a.discover=none := by
    change PortZero.links a.meet a.discover=none at noneNow
    cases e : a.meet <;> simp [e,PortZero.links] at noneNow ⊢
    exact noneNow
  have eq : (sheet h).cap=none := by change cap (afterDesk prior δ i j)=none;simp only [cap,noneNow,↓reduceIte]
  refine ⟨h.circuit.session.armed.ready.live.closed cl.1 cl.2,?_,?_⟩
  · change (sheet h).s.desk.ordered (sheet h).cap (orderedR D) (orderedC D)=task D a
    rw [eq];rfl
  have quiet : (purse prior δ).cap a ((born prior δ).rising i j).mark=none :=
    PortChart.Exit.Books.capFree (w:=purse prior δ) h.circuit.phase.forward
  rw [Sample.timed,ForestLine.Executable.Desk.order_eq
    (sheet h).sparse (sheet h).rows (sheet h).cols,eq,quiet]
  rfl

#print axioms Observed.fresh
#print axioms Observed.silent
end PortOrder
