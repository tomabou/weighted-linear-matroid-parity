import PortStripsFirst

/-! The remaining fixed body starts at a genuine cross-root collision.
The preceding phase has no assumed search, trace, or command generator. -/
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

open PortNative (Interior)
open PortChart.PriceBank (program)

def Post (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd) (reject ret cross : Nat)
    (right gap tail : Program) (fuel deg : Nat) :=
  ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    (D : Job F P) (z y : Ctrl F P) (prior : PortRosterBootPC.Ready a.tab price D z)
    (b : Cycle F P) (out : Store F) (r : Roster) (l m : Nat), D.reserve=RollRoute.reserve a.tab →
    D.header=header a.tab → Found prior b out y r l m cross →
    ∃ h : Interior a price reject ret (linked a price cross right)
        gap tail D.sc D.u fuel deg, h.inside (D.u.m-4) b.ledger y

theorem reduce {a : Recipe .rect (2*K) (4*K+1)} {fuel deg reject ret cross : Nat}
    {right gap tail : Program} (wide : 128≤header a.tab) (hc : threshold a≤fuel)
    (host : Post a price reject ret cross right gap tail fuel deg) :
    PortOrderPanel.Post a price reject ret (suffixAt a price cross right) gap tail fuel deg := by
  intro F P _ _ _ _ _ _ _ _ _ _ D z v prior δ i j bs reserve head pc observed
  obtain ⟨y,b,out,r,l,m,n,w,bound,found⟩ :=
    first a price cross right reject ret gap tail observed wide pc (Nat.le_trans (Nat.le_max_left _ _) hc) deg
  obtain ⟨h,inside⟩ := host F P D z y prior b out r l m reserve head found
  rw [routeEq]
  exact PortZeroJoin.prepend h D.positive inside found.toNode.valid found.grows found.strict w bound

theorem target (impl : ∀ k, 0<k → ∃ (a : Recipe .rect (2*k) (4*k+1))
    (reject ret cross : Nat) (right gap tail : Program) (fuel deg : Nat),
    128≤header a.tab ∧ threshold a≤fuel ∧ Post a program reject ret cross right gap tail fuel deg) :
    FiveMachine.Goal := by
  refine PortOrderPanel.target ?_
  intro k hk
  obtain ⟨a,r,t,e,b,g,l,c,deg,wide,cap,post⟩ := impl k hk
  exact ⟨a,r,t,suffixAt a program e b,g,l,c,deg,wide,Nat.le_trans (Nat.le_max_right _ _) cap,
    reduce wide cap post⟩

#print axioms reduce
#print axioms target
end PortStrips
