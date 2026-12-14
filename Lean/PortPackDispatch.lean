import PortEpochSeat
import PortChartGaugeRecordRun
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Real selector generation at the fixed PC. The ambient signed-gauge pass itself
writes the chosen ports, and reentry consumes its returned marks and permissions. -/
namespace PortGauge
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)

open StencilGaugeLane (flags)
open StencilClipLane (Bits)
open StencilPivotBuild (probe firstFee)
open PortChart.PriceBank (At ptrs read)
open StencilPivotWindow (ceiling bounds)

set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace Trim
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}


variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

variable {rmap cmap : Nat→Nat} {dest : Nat} {mat : Nat→Nat→F}


open Deck (Gap key)
open Form (Raw Patch)
open Reroll (Item control Same routed)
variable {Z Y : Nat} {fs : Nat→Nat→Bool} {ks : List Nat}

open ForestLine.Executable (Proposal)
open PortChart.Exit (Harvest Annotated rack reserve)
open PortBatchArchive (Banks)
open PortChart.Exit.Reopen (tip)
open PortChart.Exit.Reopen.Gauge (row)
open PortChart.Exit.Reopen.Gauge.Device (rotate)
open StencilPivotQueue (Pairs)
open StencilClipSpec (agrees)
open ParityPriceDigits (count)
open ParityPrice (Lex)
open ParityPeelPass (Gate)
variable {h : Harvest F P} {S₀ : Labels} {B₀ N₀ : List Nat}
   {v : PortPrefix.Book F P} {r₀ : PortRoster.Roster} {xs₀ : Pairs} {d₀ : PortPivot.Bid}
   {resume : Nat} {w : Ctrl F P} {p₀ : Region} {b : Proposal F (Lex P)}

open Form (Booklet Compiled)
open PortChart.Exit.Reopen.Gauge
open Device (RawBoard start Scene)
open Deck (Guard)
variable {routes : Nat→List Nat} {c₀ : Nat}

open PortReplayAt (Installed invoke)
open PortDispatchLedger (body)
open PortController (step)
open PortRosterPath (Linked)
open PortTwin.Masks (Feed boundary cutIn)
open PortCopyWalk (make finalBook EpochComplete)
open PortTrace (Schedule)
open PortWalkPath (Prepared)
open PortBill (lines)
open BoardCalendar (Log)
variable {ret reject root : Nat} {front back pre more : Program}
    {q₀ : Log F P} {pool : List Nat}

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}


open PortScanArena (Arena)
open PortTwin.Masks (Crossing)
variable {storage : Nat→Nat→List Nat} {start₀ : Ctrl F P}


variable {tailCmd : Cmd}


open PortCopyWalk (Complete)

theorem recordingOf (legal : u.Legal) (ok : h.Contact sc u) (busy : h.Busy u)
    (routes : Nat→List Nat) (hc : minimum a≤c₀) (deg : Nat) :
    Recording a sc u h p₀ routes c₀ deg := by
  intro x s p b bound dim eq old log room gap
  exact recordRun a (Nat.le_trans (Nat.le_max_right _ _) hc) deg legal ok busy routes p b
    bound dim eq old log room gap

theorem packExecute (ok : h.Contact sc u) (busy : h.Busy u) (renew : h.Renewal sc u routes storage)
    (sched : Schedule (lines u.m u.n) (physical u.n) v.log)
    (input : Prepared a.tab u d₀ (initialLabels u h.board.B) v s x r₀ q₀ pool sched.record)
    (desk : q₀.desk=h.front.desk)
    (none : sched.record.inside=[]) (empty : PortLedger.cuts sched.record.start=[])
    (unused : sched.exchange.rows.length=0)
    (legal : u.Legal) (hc : minimum a≤c₀) (deg : Nat)
    (link : PackSite tailCmd a ret front back reject resume pre more)
    (pc : x.pc=addr (packEntry tailCmd a pre resume))
    (free : PortTwin.Vacant (eval s) h.board.newGates) (perm : xs.Perm (h.board.X++h.board.Y))
    (feed : Feed a.tab u h p₀ x xs root) (shadow : Shadow x p₀ h)
    (region : Yard.Fenced a.tab u R h.board p₀) (ar : Arena a.tab u R x)
    (log : x.index (control a.tab u.n+17)=p₀.A)
    {charge : Nat} {success : Ctrl F P→Prop}
    (finish : ∀ y,Pack.Finished sc a.tab u d₀ R h p₀ routes storage x y→
      ∃z, Runs sc u tailCmd y z charge ∧ success z) :
    ∃w y s₂ j pairs z n,
      Complete a.tab u d₀ (initialLabels u h.board.B) v s w (PortRoster.Picks.selected r₀ xs)
        h p₀.A p₀.J s₂ j pairs (addr pre) y ∧
      success z ∧
      Segment (PortController.step (PortDispatchLedger.body a ret front back) sc u) x (jump z resume) n ∧
      n≤packSupplement a u.n c₀ deg charge+PortBill.cost (PortPrefix.diff
        (PortPrefix.spent u.n (finalBook u v s s₂ h j pairs)) (PortPrefix.spent u.n v))
        (PortResidual.tariff a c₀ deg u.n) := by
  exact packConditional ok renew sched input desk none empty unused legal hc deg link pc free perm feed shadow region ar log
    (recordingOf legal ok busy routes hc deg) finish

theorem packRepeat (ok : h.Contact sc u) (busy : h.Busy u) (renew : h.Renewal sc u routes storage)
    (sched : BoardCalendar.Flexible (lines u.m u.n) (physical u.n) v.log)
    {label : Nat→Nat} (post : PortChart.Exit.Chronicle.Placement u h.ledger sched.record.last label)
    (input : Prepared a.tab u d₀ (initialLabels u h.board.B) v s x r₀ q₀ pool sched.record)
    (desk : q₀.desk=h.front.desk)
    (legal : u.Legal) (hc : minimum a≤c₀) (deg : Nat)
    (link : PackSite tailCmd a ret front back reject resume pre more)
    (pc : x.pc=addr (packEntry tailCmd a pre resume))
    (free : PortTwin.Vacant (eval s) h.board.newGates) (perm : xs.Perm (h.board.X++h.board.Y))
    (feed : Feed a.tab u h p₀ x xs root) (shadow : Shadow x p₀ h)
    (region : Yard.Fenced a.tab u R h.board p₀) (ar : Arena a.tab u R x)
    (log : x.index (control a.tab u.n+17)=p₀.A)
    {charge : Nat} {success : Ctrl F P→Prop}
    (finish : ∀ y,Pack.Finished sc a.tab u d₀ R h p₀ routes storage x y→
      ∃z, Runs sc u tailCmd y z charge ∧ success z) :
    ∃w y s₂ j pairs z n,
      EpochComplete a.tab u d₀ (initialLabels u h.board.B) v s w (PortRoster.Picks.selected r₀ xs)
        h p₀.A p₀.J s₂ j pairs (addr pre) y ∧
      success z ∧
      Segment (PortController.step (PortDispatchLedger.body a ret front back) sc u) x (jump z resume) n ∧
      n≤packSupplement a u.n c₀ deg charge+PortBill.cost (PortPrefix.diff
        (PortPrefix.spent u.n (finalBook u v s s₂ h j pairs)) (PortPrefix.spent u.n v))
        (PortResidual.tariff a c₀ deg u.n) := by
  exact packFlexible ok renew sched post input desk legal hc deg link pc free perm feed shadow region ar log
    (recordingOf legal ok busy routes hc deg) finish

theorem packActual (ok : h.Contact sc u) (busy : h.Busy u) (renew : h.Renewal sc u routes storage)
    {events : PortLedger.Record} (count : PortTrace.Counts (physical u.n) v.log)
    (charged : FiveStoreBudget.adds v.log.edits≤111*lines u.m u.n+4)
    (fewKeys : h.ledger.cs.length+1≤4*lines u.m u.n)
    (input : Prepared a.tab u d₀ (initialLabels u h.board.B) v s x r₀ q₀ pool events)
    (desk : q₀.desk=h.front.desk)
    (legal : u.Legal) (hc : minimum a≤c₀) (deg : Nat)
    (link : PackSite tailCmd a ret front back reject resume pre more)
    (pc : x.pc=addr (packEntry tailCmd a pre resume))
    (free : PortTwin.Vacant (eval s) h.board.newGates) (perm : xs.Perm (h.board.X++h.board.Y))
    (feed : Feed a.tab u h p₀ x xs root) (shadow : Shadow x p₀ h)
    (region : Yard.Fenced a.tab u R h.board p₀) (ar : Arena a.tab u R x)
    (log : x.index (control a.tab u.n+17)=p₀.A)
    {charge : Nat} {success : Ctrl F P→Prop}
    (finish : ∀ y,Pack.Finished sc a.tab u d₀ R h p₀ routes storage x y→
      ∃z, Runs sc u tailCmd y z charge ∧ success z) :
    ∃w y s₂ j pairs z n,
      EpochComplete a.tab u d₀ (initialLabels u h.board.B) v s w (PortRoster.Picks.selected r₀ xs)
        h p₀.A p₀.J s₂ j pairs (addr pre) y ∧
      success z ∧
      Segment (PortController.step (PortDispatchLedger.body a ret front back) sc u) x (jump z resume) n ∧
      n≤packSupplement a u.n c₀ deg charge+PortBill.cost (PortPrefix.diff
        (PortPrefix.spent u.n (finalBook u v s s₂ h j pairs)) (PortPrefix.spent u.n v))
        (PortResidual.tariff a c₀ deg u.n) := by
  exact packMeasured ok renew count charged fewKeys input desk legal hc deg link pc free perm feed shadow region ar log
    (recordingOf legal ok busy routes hc deg) finish

theorem restockRepeat (ok : h.Contact sc u) (busy : h.Busy u) (renew : h.Renewal sc u routes storage)
    (sched : BoardCalendar.Flexible (lines u.m u.n) (physical u.n) v.log)
    {label : Nat→Nat} (post : PortChart.Exit.Chronicle.Placement u h.ledger sched.record.last label)
    (input : Prepared a.tab u d₀ (initialLabels u h.board.B) v s x r₀ q₀ pool sched.record)
    (desk : q₀.desk=h.front.desk)
    (legal : u.Legal) (hc : minimum a≤c₀) (deg : Nat)
    (link : PackSite (PortSeat.fileRun a.tab) a ret front back reject resume pre more)
    (pc : x.pc=addr (packEntry (PortSeat.fileRun a.tab) a pre resume))
    (free : PortTwin.Vacant (eval s) h.board.newGates) (perm : xs.Perm (h.board.X++h.board.Y))
    (feed : Feed a.tab u h p₀ x xs root) (shadow : Shadow x p₀ h)
    (region : Yard.Fenced a.tab u R h.board p₀) (ar : Arena a.tab u R x)
    (log : x.index (control a.tab u.n+17)=p₀.A)
    (wide : 128≤header a.tab)
    (old : PortSeat.Hooks x u.n R h.ledger routes)
    (loc : PortSeat.Locator x u.n R) :
    ∃w y s₂ j pairs z n,
      EpochComplete a.tab u d₀ (initialLabels u h.board.B) v s w (PortRoster.Picks.selected r₀ xs)
        h p₀.A p₀.J s₂ j pairs (addr pre) y ∧
      PortSeat.Restocked sc a.tab u d₀ R h p₀ routes storage x z ∧ z.pc=resume ∧
      Segment (PortController.step (PortDispatchLedger.body a ret front back) sc u) x z n ∧
      n≤packSupplement a u.n c₀ deg (PortSeat.fileFee u.n)+PortBill.cost (PortPrefix.diff
        (PortPrefix.spent u.n (finalBook u v s s₂ h j pairs)) (PortPrefix.spent u.n v))
        (PortResidual.tariff a c₀ deg u.n) := by
  exact restockFlexible ok renew sched post input desk legal hc deg link pc free perm feed shadow region ar log
    (recordingOf legal ok busy routes hc deg) wide old loc

theorem restockActual (ok : h.Contact sc u) (busy : h.Busy u) (renew : h.Renewal sc u routes storage)
    {events : PortLedger.Record} (count : PortTrace.Counts (physical u.n) v.log)
    (charged : FiveStoreBudget.adds v.log.edits≤111*lines u.m u.n+4)
    (fewKeys : h.ledger.cs.length+1≤4*lines u.m u.n)
    (input : Prepared a.tab u d₀ (initialLabels u h.board.B) v s x r₀ q₀ pool events)
    (desk : q₀.desk=h.front.desk)
    (legal : u.Legal) (hc : minimum a≤c₀) (deg : Nat)
    (link : PackSite (PortSeat.fileRun a.tab) a ret front back reject resume pre more)
    (pc : x.pc=addr (packEntry (PortSeat.fileRun a.tab) a pre resume))
    (free : PortTwin.Vacant (eval s) h.board.newGates) (perm : xs.Perm (h.board.X++h.board.Y))
    (feed : Feed a.tab u h p₀ x xs root) (shadow : Shadow x p₀ h)
    (region : Yard.Fenced a.tab u R h.board p₀) (ar : Arena a.tab u R x)
    (log : x.index (control a.tab u.n+17)=p₀.A)
    (wide : 128≤header a.tab)
    (old : PortSeat.Hooks x u.n R h.ledger routes)
    (loc : PortSeat.Locator x u.n R) :
    ∃w y s₂ j pairs z n,
      EpochComplete a.tab u d₀ (initialLabels u h.board.B) v s w (PortRoster.Picks.selected r₀ xs)
        h p₀.A p₀.J s₂ j pairs (addr pre) y ∧
      PortSeat.Restocked sc a.tab u d₀ R h p₀ routes storage x z ∧ z.pc=resume ∧
      Segment (PortController.step (PortDispatchLedger.body a ret front back) sc u) x z n ∧
      n≤packSupplement a u.n c₀ deg (PortSeat.fileFee u.n)+PortBill.cost (PortPrefix.diff
        (PortPrefix.spent u.n (finalBook u v s s₂ h j pairs)) (PortPrefix.spent u.n v))
        (PortResidual.tariff a c₀ deg u.n) := by
  exact restockMeasured ok renew count charged fewKeys input desk legal hc deg link pc free perm feed shadow region ar log
    (recordingOf legal ok busy routes hc deg) wide old loc

#print axioms packExecute
#print axioms packRepeat
#print axioms packActual
#print axioms restockRepeat
#print axioms restockActual
end Trim
end PortGauge

