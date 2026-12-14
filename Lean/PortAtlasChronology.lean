import PortAtlasWake
/-! Every physical zero or strict decision is given a genuine chronological
sample. Inserting a zero cap is restricted to actual immediate contacts. -/
namespace PortAtlas
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortRecordBank (Trees)
open PortRecordStart (Banks output roles)
open PortFreshBank (Space)
open PortScanArena (Arena Protected)
open StencilRelink (Buffer)
open StencilStartup (directory)
open FiveBound (width)
open TensorBlocks (Table)
open StencilPort (header)
open PortLaunch.Records (base)
open ForestLine.Executable (Desk)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd}
open PortFreshBank (top)
open PortScanArena (mark)
open PortChart.Replay (Untouched hop jumped hopRun many manyRun)
variable {u : Input F P} {i j p q n m R : Nat}
open PortRole (Plan Rebuilt rebuild task)
open PortLaunch.Records (ptr Item)
open PortSeedPair (floor plant pad)
open PortScanTariff (packet)
open PortCold (Sealed)
variable {a : Desk F P} {prior : Request t price D x}
open PortLaneProofBill (orient)
open PortClockShift (snapshot snapshotRun pair)
variable {e : Nat×Nat} {v w : Ctrl F P}
open ParityPrice (Lex half)
open PortRole (bank bits armAt)
open PortClockShift (code shifted halve atHalf sweepRun delta cache)
open PortAtlasShift (role)
variable {δ : Lex P}
open PortClip (Circuit Tags)
open ForestLine.Executable (Frontline)
open PortChart.Exit (Books)
open PortPulse (Archive)
open PortLedger (Record)
open BoardCalendar (Log)
open PortPivot (Bid)
open PortRoster (Roster)
variable {J : Type} {A : J→Nat→F} {rs : List J} {E xs : List Nat}
  {f : Frontline F P} {s : FiveStore.Store F} {d : Bid} {S : Labels}
  {r : Roster} {book : PortPrefix.Book F P} {rec : Record}
  {q₀ : Log F P} {ac : Archive} {w₀ : Books P} {sc : Scalars P}
open PortScanRecovered (labels roster)
open PortOrder (Order)
open PortLaunch (orderedR orderedC canonicalAxes)
open ParityGuard (Closed)
open PortZero (post)
open PortChart.Exit.Sweeper (Clear)
open PortClip (noted)
open BoardCalendar (Sample)
open PortOuterDebit (put)
variable {orig : Ctrl F P}
variable {c : Cycle F P}
open FiveScanOuter (Snapshot Chain Step)
open PortPrefix (Certified Extends size)
open PortLedger (UniqueIn)
open PortBill (lines)
open PortClip (Linked)
open PortFreshLog (Stock)
open PortRisenCalendar (nextGrowth sameStock exactStep)
open PortZeroBill (note)
variable {boot : PortRosterBootPC.Ready t price D orig} {b : Cycle F P}


abbrev Page (F P : Type) := Snapshot Nat Nat (Lex P) F

def Panel.sample (h : Panel t D orig c rec x) : Sample F P :=
  ⟨c.log,PortOrder.cap c.desk,orderedR D,orderedC D,
    by rw [h.actual.session.desk,h.order.rows]; exact (canonicalAxes D).2.1,
    by rw [h.actual.session.desk,h.order.cols]; exact (canonicalAxes D).2.2,
    by rw [h.actual.session.desk]; exact h.actual.session.armed.ready.live.sparse⟩

theorem Panel.axis (h : Panel t D orig c rec x) :
    UniqueIn h.sample.shot.task.xs (List.range (physical D.u.n)) :=
  ⟨h.sample.perm.nodup_iff.mpr h.sample.sparse.1,
    fun _ m=>List.mem_range.mpr (h.actual.prepared.loaded.stock.high _
      (h.sample.perm.mem_iff.mp m))⟩

theorem Panel.instant (h : Panel t D orig c rec x) (contact : post c.desk≠none) :
    h.sample.timed D.sc=some 0 := by
  rw [Sample.timed,Desk.order_eq h.sample.sparse h.sample.rows h.sample.cols]
  have eq : h.sample.cap=some 0 := by simp [sample,PortOrder.cap,contact]
  rw [eq]
  exact PortChart.Exit.Sweeper.zeroClock h.sample.sparse D.sc

theorem Panel.deferred (h : Panel t D orig c rec x) (quiet : post c.desk=none) :
    h.sample.shot.task=task D c.desk ∧ h.sample.timed D.sc=c.clock D := by
  have eq : h.sample.cap=none := by simp [sample,PortOrder.cap,quiet]
  have desk : h.sample.s.desk=c.desk := h.actual.session.desk
  constructor
  · change h.sample.s.desk.ordered h.sample.cap (orderedR D) (orderedC D)=_
    rw [eq,desk]
  have uncapped : c.purse.cap c.desk c.line.mark=none :=
    PortChart.Exit.Books.capFree h.actual.phase.forward
  rw [Sample.timed,Desk.order_eq h.sample.sparse h.sample.rows h.sample.cols]
  unfold Cycle.clock
  rw [eq,uncapped,desk]

structure Tail (D : Job F P) (c : Cycle F P) (s : Page F P) : Prop where
  valid : Certified D.u.m D.u.n c.ledger
  log : ∃ ss : List (Page F P),
    c.ledger.log.outer=(ss++[s]).map Snapshot.task ∧
    (∀ a∈ss++[s],UniqueIn a.task.xs (List.range (physical D.u.n))) ∧
    Chain Step (ss++[s])

theorem appendStep {A : Type} {r : A → A → Prop} {a b : A} {ss : List A}
    (h : Chain r (ss++[a])) (k : r a b) : Chain r ((ss++[a])++[b]) := by
  induction ss with
  | nil => exact ⟨k,True.intro⟩
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨h.1,ih h.2⟩
    | cons u us => exact ⟨h.1,ih h.2⟩

theorem initialTail (h : PortOrder.Observed boot δ x i j trees) :
    Tail D (bornAt h) (start h).sample.shot := by
  refine ⟨h.second.valid,⟨[(note boot).shot],rfl,?_,⟨h.second.chron,True.intro⟩⟩⟩
  intro a m
  rcases List.mem_cons.mp m with rfl|m
  · exact (PortLaunch.canonicalAxes D).1
  obtain rfl := List.mem_singleton.mp m
  exact (start h).axis

#print axioms Panel.deferred
#print axioms initialTail
end PortAtlas
