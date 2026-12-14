import PortEpochBoot
import PortEpochRoute
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The locator and first q-file are installed once. They are charged
to the first period, not repeatedly to single incremental bills. -/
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

open PortResidual (period)
open PortSeedStage (threshold)

def allowance (a : Recipe .rect (2*K) (4*K+1)) :=
  max (PortEpochRoute.minimum a) (max (PortStrips.threshold a)
    (PortSeedStage.threshold a.tab+4122))

theorem room (a : Recipe .rect (2*K) (4*K+1)) {n : Nat} (hn : 0<n)
    (hc : allowance a≤fuel) (deg : Nat) :
    period a (PortSeedStage.threshold a.tab) deg n + (2+installFee n) ≤ period a fuel deg n := by
  let k:=PortSeedStage.threshold a.tab
  have rate : PortAdaptive.factor (total a k) deg n+4122 ≤
      PortAdaptive.factor (total a fuel) deg n := by
    have grow : total a k+4122≤total a fuel := by
      unfold total
      change max _ (max _ (k+4122))≤fuel at hc
      omega
    have p := Nat.mul_le_mul_right ((n.log2+1)^deg) grow
    rw [Nat.add_mul] at p
    exact Nat.le_trans (Nat.add_le_add (Nat.le_refl _)
      (Nat.le_mul_of_pos_right 4122 (Nat.pow_pos (Nat.succ_pos n.log2)))) p
  unfold PortResidual.period PortResidual.tariff
  rw [PortFuel.scale,PortFuel.scale]
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ rate)
  rw [Nat.add_mul]
  refine Nat.add_le_add (Nat.le_refl _) ?_
  have p : 0<physical n := by unfold physical;omega
  have z : 0<physical n*physical n*width n:=Nat.mul_pos (Nat.mul_pos p p) (FiveBound.width_pos hn)
  unfold installFee
  rw [←Nat.mul_assoc (physical n)]
  simp only [PortBill.cost,PortBill.ceiling,PortBill.rent,PhaseMachine.Bill.price,Nat.pow_two,
    Nat.mul_assoc 60]
  omega

#print axioms room
end Boot
end PortStrips

