import BoardChronicleTied
import BoardEpochCopyCase
namespace PortAtlasPC
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open TensorBlocks (Table)
open StencilPort (header)
open PortLaneColdLaunch (Init cursor middle)
open RollKernel (Recipe)
open PortRecordBank (Trees)
open PortScanTariff (packet)
open PortController (join step)
open PortTracked (body)
open PortBill (physical)
open ParityPrice (Lex)
open PortDiscoveryWake (Lit front land motion)
open PortPrimePC (Landed fee)
open PortAtlas (Cycle End charge core)
open PortClip (rootsFee)
open PortPrimePanel (landAt prefixAt place)
open PortZeroBill (log)
open PortNative (Interior)
open PortOrder (probe detect Observed)
open PortChart.PriceBank (program)
set_option maxHeartbeats 3400000
set_option maxRecDepth 7300
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {price : Cmd}
  {prior : PortRosterBootPC.Ready t price D z} {k K i j : Nat} {δ : Lex P}

open PortOrderProgram (left entry)
open PortOrderPanel (lead resume)
open PortNativePC (beginAt)


open PortTracked (debit start)
open PortResidual (period)
variable {u : Input F P} {c C : Nat}

open PortPrefix (spent diff)
open PortResidual (tariff)
open PortDispatchLedger (kernel)

open PortArm.Stack (readFork)
open PortClip (ExchangeAt)
open ForestLine.Executable (Fork)
variable {b : Cycle F P} {same cross : Nat}


open PortChart.Exit (indexWords)
theorem Reached.tied (h:Reached prior b y i j same cross) (charts:PortEpoch.Complete D b) :
    PortEpoch.Tied D b := by
  obtain ⟨_,first,_⟩:=h.trace
  exact ⟨charts,PortChart.Exit.Chronicle.cold first.atHit.toPanel.blank⟩
#print axioms Reached.tied
end PortAtlasPC
namespace PortStrips
open PortWorld
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key Word sweep
open PortBill (physical)
open PortRecordBank (Trees)
open PortScanArena (Arena Protected mark)
open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : Request t price D x}
open PortRoster (Roster)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending)
open BoardCalendar (Log)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
open PortRole (Words)
open PortRefresh (Plan Prices)
open PortScanTariff (packet)
open PortLaunch.Records (ptr)
open ParityGuard (Closed)
variable {u : Input F P} {R : Nat} {r : Roster} {a : Desk F P} {d : Bid}
  {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E xs : List Nat} {f : Frontline F P}
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}


open PortRefresh (Filled)
open PortDeadlineMerge (key)
open PortRole (bank)
open PortZero (post)
variable {i j : Nat}

open PortOrder (contact Branch)
open PortClockShift (pair Stable)
open PortChart.Replay (jumped hop hopRun)
open PortClip (capture)

open BoardCalendar (Sample)
open PortLedger (UniqueIn)
open ParityPrice (Lex)
open PortRefresh (task period)
variable {δ : Lex P}

open PortAtlas (Cycle Page Tail amount weight extendMore appendStep)
open PortCue (Invoiced SettledLedger ActiveClaims)
open PortBill (lines)
open PortPulse (wakeAt)
open PortClockShift (pair)
open PortPrefix (spent diff Certified Extends size)
open PortRisenCalendar (nextGrowth sameStock exactStep)
open PortOuterDebit (put)
open FiveScanOuter (Chain Step Snapshot)
variable {c b : Cycle F P} {prev cur later : PortPrefix.Book F P}

open PortOrder (Quiet Word commands commandsRun endAt)
open PortFreshBank (Space Stored)
open PortRefresh (initial)
open PortShadow (Signed Static)
open PortClip (Encounter)
open PortChart.Replay (Untouched)
variable {k : Nat} {ys : List Nat}
open PeelArray (Block)
variable {n p l b₀ e : Nat}
open ForestLine.Executable (Shelf Clip)
open PortChart.Exit.Sweeper (scan probe sweep order)
open PortRoster (edit)
open PortRoster.Stem (active)
open PortRoster.Roles (Notice leftClass rightClass)
open PortClip (painted site)
variable {next old : Desk F P}
open PortCue (SweepReturn)
open PortPulse (renameAt)
open PortScanRecovered (roster labels)
open RollKernel (Recipe)
variable {K : Nat}
open PortClip (roots rootsFee Tested)
open PortCue (sweptBook)
open PortPulseRetire (retired)
open PortClip (released)
variable {o : FiveStore.Op F} {out : Store F} {γ ι : Nat}
open PortBill (cost)
open PortResidual (tariff)
open PortController (step join)
open PortTracked (body front back)
open PortNativePC (beginAt codeSite)
open PortScanBoot (middle)
open PortDispatchLedger (kernel)
open PortDispatchSteps (total)
variable {fuel deg reject ret cross : Nat} {left right gap tail : Program}
open PortSplitPC (chunk)
open PortCue (signedSite)
variable {a₀ : Recipe .rect (2*K) (4*K+1)}
open FiveStoreBudget (adds forced force credit)
open PortPulseRetire (edge ops)
open PortLedger (created absorbed expanded Outside)
open PortTrace (Schedule Annotation Ticket rankSlot stageSlot)
open PortChart.Exit.Sweeper.Evict (arity)
open FiveRoundsWork (Batch)
open PortPulse (book waiting pause discover)
variable {orig : Ctrl F P} {boot : PortRosterBootPC.Ready t price D orig}
open PortAtlas (Panel Actual Evidence)
open PortScanRecovered (start)
open PortPivot (normalized)
open SinglePortStart (ordinary units)
open ParityBud (ends)

open PortOrder (Emit spare Turn Fixed guardAt avoidAt firstReg secondReg side tag inRange exactRange
  headEq weakOrder tailList)
open PortController (span)
open ParityPriceDigits (count)
variable {row : Bool} {reg : Nat} {data : List Nat}

open PortOrder (Observed)
open PortOrderPanel (resume)
variable {prior₀ : PortRosterBootPC.Ready a₀.tab price D orig}




open PortChart.Exit (indexWords)
open PortEpoch (contact)
open PortChart.Exit.Chronicle (carried)
open PortChart.Exit.Compact (accounts)
open PortChart.Exit (reserve)
open PortController (span)
theorem Found.credited {prior₀ : PortRosterBootPC.Ready t price D orig}
    (hit:Found prior₀ b s x r i j cross) (complete:PortEpoch.Tied D b) :
    ∃ notes routes storage,notes=indexWords b.line b.purse storage ∧
      PortEpoch.Charts D b.line b.purse routes storage ∧
      PortEpoch.History D b notes routes ∧
      (contact b notes i j).Renewal D.sc D.u routes storage ∧
      PortChart.Exit.Compact.Renewed D.sc D.u (contact b notes i j) routes storage ∧
      carried D.u (accounts (span D.u) (reserve (contact b notes i j).board)) ∧
      ParityDefect.defect ((contact b notes i j).restarted D.u routes).desk.shelf.B
        (PortChart.Exit.graph D.u) + 4=D.u.m ∧
      PortEpoch.Unused t D.u (contact b notes i j) D.d b.ledger s r b.log b.pool x := by
  obtain ⟨notes,routes,storage,e,c,h,go,renewed,defect,unused⟩:=hit.renewed complete.chart
  have p : carried D.u (contact b notes i j).ledger:=complete.forest
  exact ⟨_,_,_,e,c,h,go,renewed,p.restart go.restart,defect,unused⟩
#print axioms Found.credited
end PortStrips
