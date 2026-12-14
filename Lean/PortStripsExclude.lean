import PortStripsDeposit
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


variable {Q : Prop} [Decidable Q] {cmd : Cmd}

def triple : List Nat := [63,64,66]

def Printing (sc : Scalars P) (u : Input F P) (x : Ctrl F P) (cmd : Cmd) (n : Nat)
    (Q : Prop) [Decidable Q] :=
  ∃ y, Runs sc u cmd x y n ∧ Turn x y (if Q then triple.map x.index else [])

theorem Printing.yes (i j : Nat) (h : Printing sc u x cmd n Q) :
    Printing sc u x (guardAt i j cmd) (n+3) (x.index i=x.index j ∧ Q) := by
  obtain ⟨y,r,g⟩ := h
  by_cases e : x.index i=x.index j
  · exact ⟨y,(Runs.eq e r skip).mono (by omega),by simp only [e,true_and];exact g⟩
  exact ⟨x,(Runs.ne e (Runs.skip sc u x) cmd).mono (by omega),
    by simp only [e,false_and,↓reduceIte];exact Turn.id g.high⟩

theorem Printing.no (i j : Nat) (h : Printing sc u x cmd n Q) :
    Printing sc u x (avoidAt i j cmd) (n+3) (x.index i≠x.index j ∧ Q) := by
  obtain ⟨y,r,g⟩ := h
  by_cases e : x.index i=x.index j
  · exact ⟨x,(Runs.eq e (Runs.skip sc u x) cmd).mono (by omega),
      by simp only [e,ne_eq,not_true_eq_false,false_and,↓reduceIte];exact Turn.id g.high⟩
  exact ⟨y,Runs.ne e r skip,by simp [e];exact g⟩


def testRaw (row : Bool) :=
  block [.get 70 65] ;;ₚ avoidAt 63 (firstReg row) (avoidAt 63 (secondReg row)
    (guardAt 68 70 (deposit triple)))

theorem testRawRun (sc : Scalars P) (u : Input F P) (row : Bool) (lo : 100≤x.index 73) :
    Printing sc u x (testRaw row) 17 (x.index 63≠x.index (firstReg row) ∧
      x.index 63≠x.index (secondReg row) ∧ x.index 68=x.index (x.index 65)) := by
  let y := after sc x [.get 70 65]
  have r : Turn x y [] := (Turn.id lo).scratch 70 (by decide) (by decide) _
  have start : Printing sc u y (deposit triple) 7 True := by
    obtain ⟨z,g,h⟩ := depositRun sc u triple (by simp [triple]) r.next
    exact ⟨z,g,h⟩
  obtain ⟨z,g,e⟩ := (((start.yes 68 70).no 63 (secondReg row)).no 63 (firstReg row))
  have l : y.index (firstReg row)=x.index (firstReg row) := by cases row <;> rfl
  have l' : y.index (secondReg row)=x.index (secondReg row) := by cases row <;> rfl
  simp only [l,l',and_true] at e
  exact ⟨z,(straight sc u x [.get 70 65]).seq g,r.join e⟩

#print axioms testRawRun
end PortStrips
