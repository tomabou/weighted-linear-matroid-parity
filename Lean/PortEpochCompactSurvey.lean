import PortEpochDispatchSwap
import PortEpochSeat
import PortChartRoundInvariant
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The remapped matrix, not the just-completed ambient pre-compaction table,
is the exact initializer of the next local account. The counter object is fresh,
while mask, signed, order, guard and archive data stay attached to the real replay. -/
namespace PortEpoch
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical Word
open PortBill (physical cost ceiling resetLimit)
open PortPrefix (Certified Extends Book spent diff size tab)

open PortTracked (body front back)
open PortController (step join)
open PortResidual (period tariff monotone)
open PortDispatchLedger (kernel)

open RollKernel (Recipe)
open TensorBlocks (Table)
open FiveBound (width)
open StencilPort (header)
open PortGauge.Trim (dualSupplement squareFee passFee)

set_option maxHeartbeats 2800000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false
variable {K fuel deg n extra reject ret : Nat} {a : Recipe .rect (2*K) (4*K+1)}

open PhaseMachine (Bill)
open PortBill (invoice visits)
open PortPrefix (sum_more resets_more)
open FiveStoreBudget (adds)
open FiveScanCost (total)
open FiveIndexCost (paths)
open ParityPrice (Lex)
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {v w : Book F P} {m : Nat}
  {D : Job F P} {x y z : Ctrl F P} {price : Cmd} {middle right gap tail : Program}
  {cross C : Nat}

open PortGauge.Trim (Shadow)
open PortGauge.Trim.Yard (allocate)
open PortGauge.Trim.Yard.Ink (Site Dossier)
open PortGauge.Reroll (control)
open PortChart.Exit (Harvest)
open PortBill (lines)
open PortScanArena (Arena)
open PortWalkPath (Prepared)
open PortCopyWalk (finalBook)
open PortTrace (Schedule)
open FiveStore (Store eval)
open PortPivot (Bid)
open PortRoster (Roster)
open PortStrips (linked Found)
open PortAtlas (Cycle)
open BoardCalendar (Log)
open ParityDefect (defect)
variable {h : Harvest F P} {d : Bid} {s : Store F} {r : Roster}
  {q : Log F P} {pool xs : List Nat} {R resume i j : Nat} {copy : Bool} {onset more : Program}
  {routes : Nat→List Nat} {b : Cycle F P}

open PortChart.Exit (graph Roots SignedDiary)
open PortChart.Exit.Reopen.Gauge.Mixed (Folios)
open PortPivot (phase2)
variable {t : Table} {orig : Ctrl F P} {prior : PortRosterBootPC.Ready t price D orig}
   {notes : Nat→List Nat}

open PortController (span)
open PortChart.Exit (indexWords Double Escorts)
variable {storage : Nat→Nat→List Nat}


open PortBufferStart (blank)
open PortChart.Exit.Compact
open PortSeat (Restocked)
variable {storage : Nat→Nat→List Nat} {p : PortGauge.Trim.Region}

def compactBlank (u : Input F P) (h : Harvest F P) (routes : Nat→List Nat) : Book F P :=
  blank (PortChart.Exit.Compact.next u h routes).desk.shelf.M

theorem compactZero (u : Input F P) (h : Harvest F P) (routes : Nat→List Nat) :
    spent u.n (compactBlank u h routes)=⟨0,0,0,0⟩ := PortBufferStart.empty _ _

theorem compactAccount (legal : u.Legal) (h : Harvest F P) (routes : Nat→List Nat) :
    Account u.n (compactBlank u h routes) :=
  Account.ofCertified legal.1 legal.2.1 (PortBufferStart.certified _ _ _)

theorem readRenewal (a : Restocked sc t u d R h p routes storage x y) :
    PortChart.Exit.Compact.Renewed sc u h routes storage := by
  obtain ⟨_,e,_⟩:=a.journey
  obtain ⟨_,f,_⟩:=e.trace
  exact f.renewed

def compactSurvey (a : Restocked sc t u d R h p routes storage x y) :
    Survey t sc u (compactBlank u h routes) y where
  line := PortChart.Exit.Compact.next u h routes
  purse := PortSeat.goods u h
  routes := PortChart.Exit.Compact.routed (span u) h routes
  notes := indexWords (PortChart.Exit.Compact.next u h routes) (PortSeat.goods u h)
    (PortChart.Exit.Compact.kept (span u) (PortChart.Exit.reserve h.board) (h.reload sc u storage))
  bid := d
  store := FiveStore.initial (PortChart.Exit.Compact.next u h routes).desk.shelf.M
  present := (readRenewal a).ready.present
  diary := (readRenewal a).invariant.diary
  roots := (readRenewal a).invariant.roots
  folios := (readRenewal a).ready.folios
  aliases := ⟨id,a.current.plan.bound, by rw [List.map_id];exact a.current.plan.clear⟩
  buffer := a.current.live
  table := by
    intro i _ j _
    rw [FiveStore.initial_exact]
    rfl
  history := rfl
  flags := by
    rw [(readRenewal a).exactB]
    exact a.banks

theorem compactPages (a : Restocked sc t u d R h p routes storage x y) :
    Pages (compactSurvey a) :=
  ⟨(readRenewal a).ready.both,⟨_,(readRenewal a).archived⟩,(readRenewal a).escorts⟩

theorem compactInstalled (c : Archive t sc u z)
    (a : Restocked sc t u c.bid c.base c.event p c.path storage x y) :
    Installed c (compactSurvey a) := ⟨rfl,rfl,rfl,rfl⟩

theorem compactDefect (a : Restocked sc t u d R h p routes storage x y) :
    defect h.front.desk.shelf.B (graph u)=(compactSurvey a).deficit+2 :=
  (readRenewal a).drop

#print axioms compactSurvey
#print axioms compactPages
#print axioms compactInstalled
#print axioms compactDefect
end PortEpoch

