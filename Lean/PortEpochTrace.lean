import PortEpochOrdered
import PortEpochPacked

/-!
Reachability is solely a fact about executed instructions and the
current tape, never an assertion that the next branch can execute.
For the encounter PC there is a witnessed start and an actual step
count. Semantic descriptions of that same past are **existential**:
a paired producer need carry one archive, not every proof annotation.
-/
namespace PortEpoch.Physical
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

open PortGauge.Trim.Yard (vault)
open PortChart.Exit (indexWords)
open PortChart.PriceBank (program)
open PortEpoch.Later (Policy)
variable {pre₀ full : Program} {no elapsed : Nat}

def Reached (code : Program) (sc : Scalars P) (u : Input F P) (x : Ctrl F P) : Prop :=
  ∃ j, Segment (step code sc u) u.start x j

theorem Reached.move (h : Reached full sc u x)
    (path : Segment (step full sc u) x y j) : Reached full sc u y := by
  obtain ⟨i,p⟩:=h
  exact ⟨_,join p path⟩

/-- A receipt is about the prefix only: exact elapsed time, ledger,
selected physical meeting, and actual semantic pages on that meeting.
It does not require even one instruction beyond the encounter PC. -/
structure Receipt (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd) (D : Job F P)
    (cross fuel deg : Nat) (x : Ctrl F P) (elapsed : Nat) where
  origin : Ctrl F P
  prior₀ : PortRosterBootPC.Ready a.tab price D origin
  cycle : Cycle F P
  store : Store F
  roster : Roster
  from₀ : Nat
  to₀ : Nat
  routes : Nat→List Nat
  storage : Nat→Nat→List Nat
  seen : Found prior₀ cycle store x roster from₀ to₀ cross
  records : Charts D cycle.line cycle.purse routes storage
  paid : elapsed ≤ period a fuel deg D.u.n+
      cost (spent D.u.n cycle.ledger) (tariff a fuel deg D.u.n)

variable (r₀ : Receipt a price D cross fuel deg x elapsed)

abbrev Receipt.event :=
  contact r₀.cycle (indexWords r₀.cycle.line r₀.cycle.purse r₀.storage) r₀.from₀ r₀.to₀

abbrev Receipt.base := r₀.origin.index 2

theorem Receipt.history : History D r₀.cycle
    (indexWords r₀.cycle.line r₀.cycle.purse r₀.storage) r₀.routes :=
  ⟨r₀.records.diary r₀.seen.ready.state.circuit.phase.base,
    r₀.records.roots,r₀.records.folios,r₀.records.basis⟩

theorem Receipt.reload : r₀.event.Renewal D.sc D.u r₀.routes r₀.storage :=
  r₀.records.loaded r₀.seen

/-- This history projection can be strengthened by a particular
implementation to remember extra scratch locations. Nonempty does
not quantify universally over diary choices. -/
structure Encounter (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd)
    (D : Job F P) (pre : Program) (cross fuel deg : Nat) (x y : Ctrl F P)
    (elapsed : Nat) : Prop where
  raw : Reached pre D.sc D.u x
  start : PortTracked.Start a.tab price D x
  trace : Segment (step pre D.sc D.u) x y elapsed
  current : y.pc=cross
  past : Nonempty (Receipt a price D cross fuel deg y elapsed)

theorem Encounter.reached (m : Encounter a price D full cross fuel deg x y elapsed) :
    Reached full D.sc D.u y := m.raw.move m.trace

theorem arrive (a : Recipe .rect (2*K) (4*K+1)) (reject ret cross : Nat)
    (right gap tail : Program) (ht : D.header=header a.tab) (wide : 128≤header a.tab)
    (hc : PortStrips.threshold a≤fuel) (deg : Nat) (st : PortTracked.Start a.tab price D x)
    (path : Reached (body a price reject ret (linked a price cross right) gap tail) D.sc D.u x) :
    ∃ y j, Encounter a price D (body a price reject ret (linked a price cross right) gap tail)
      cross fuel deg x y j := by
  obtain ⟨v,y,p,b,s,r,i,k,j,run,time,hit,pages⟩ :=
    recorded a reject ret cross right gap tail ht wide hc deg st
  obtain ⟨routes,storage,table⟩ := pages
  exact ⟨y,j,path,st,run,hit.pc,⟨v,p,b,s,r,i,k,routes,storage,hit,table,time⟩⟩

#print axioms Receipt.reload
#print axioms Encounter.reached
#print axioms arrive
end PortEpoch.Physical
