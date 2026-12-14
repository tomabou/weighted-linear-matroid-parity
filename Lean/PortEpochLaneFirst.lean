import PortEpochBootLow
import PortEpochLaneRun
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Actual first crossing: one priced entry, then the complete measured
sequence with stocked physical registry, exact allocator, and visit lanes. -/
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



namespace Boot
open PortGauge.Trim.Yard (vault roof)
open PortGauge.Trim.Yard.Files (Space)
open PortGauge.Trim.Yard.Files.Repair (BootFrame installBootRun installBoot installFee)
open FiveBound (width)
open PortScanArena (limit)

open PortArchiveRoute (Stock)

open PortResidual (monotone)
open PortLaneColdLaunch (cursor)
open PortEpoch (booked)


theorem crossing (a : Recipe .rect (2*K) (4*K+1)) (reject ret cross : Nat)
    (right gap tail : Program) (ht : D.header=header a.tab) (wide : 128≤header a.tab)
    (hc : allowance a≤fuel) (deg : Nat) (st : PortTracked.Start a.tab price D x) :
    ∃ (orig y : Ctrl F P) (prior : PortRosterBootPC.Ready a.tab price D orig)
      (b : Cycle F P) (out : Store F) (r : Roster) (l m n : Nat),
      Segment (step (body a price reject ret (linked a price cross right) gap tail)
        D.sc D.u) x y n ∧
      n ≤ PortResidual.period a fuel deg D.u.n+
        cost (spent D.u.n b.ledger) (tariff a fuel deg D.u.n) ∧
      Found prior b out y r l m cross ∧ PortEpoch.Tied D b ∧
      Stock a.tab D (orig.index 2) out y r b ∧ Lane D b out := by
  obtain ⟨o,v,p,c,l,m,n,e,pay,pc,node,good,ext,sm,charts,st₀,lane⟩ :=
    aboardBounded a reject ret cross right gap tail ht wide hc deg st
  have margin : PortEpochRoute.minimum a≤fuel := Nat.le_trans (Nat.le_max_left _ _) hc
  obtain ⟨y,b,out,r,i',j',w,run,fees,atEnd,last,budget,cht,stock,low⟩ :=
    Node.runBounded a price (prefixAt a price cross) cross right reject ret gap tail
      node charts st₀ lane wide pc good margin deg
  have mono : size c.ledger≤size b.ledger := by
    unfold size
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add budget.edits.length_le
      budget.reads.length_le) budget.outer.length_le) budget.inner.length_le
  have stepUp := PortPrefix.progress D.positive node.valid last.toNode.valid budget
  have dues := PortEpoch.booked stepUp.1 (tariff a fuel deg D.u.n)
  unfold debit at fees
  refine ⟨o,y,p,b,out,r,i',j',_,join e run,?_,
    ⟨last,atEnd,extendMore ext budget,Nat.lt_of_lt_of_le sm mono⟩,cht,stock,low⟩
  omega

#print axioms crossing
end Boot
end PortStrips

