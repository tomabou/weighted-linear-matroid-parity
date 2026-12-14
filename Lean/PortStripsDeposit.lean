import PortStripsUnspent
import PortShadowAtlas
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


def saveOne (reg : Nat) : List Atom := [.save 73 reg,.inc 73]

theorem saveOneRun (reg : Nat) (sc : Scalars P) (lo : 100≤x.index 73) :
    Emit x (after sc x (saveOne reg)) [x.index reg] ∧
    ∀ i,63≤i → i≤68 → (after sc x (saveOne reg)).index i=x.index i := by
  have ne : x.index 73≠73 := by omega
  simp only [saveOne,after,act,set_ne _ _ (Ne.symm ne)]
  refine ⟨⟨lo,?_,?_,?_,rfl,rfl,rfl⟩,?_⟩
  · rw [set_eq];rfl
  · exact ⟨(set_ne _ _ ne).trans (set_eq _ _ _),trivial⟩
  · intro i a b
    rw [set_eq] at b
    unfold spare at a
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
  intro i l r
  rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]


def deposit : List Nat → Cmd
| [] => skip
| reg::more => block (saveOne reg) ;;ₚ deposit more

theorem depositRun (sc : Scalars P) (u : Input F P)
    (data : List Nat) (bound : ∀ i∈data,i≤68) (lo : 100≤x.index 73) :
    ∃ y,Runs sc u (deposit data) x y (2*data.length+1) ∧ Turn x y (data.map x.index) := by
  induction data generalizing x with
  | nil => exact ⟨x,(Runs.skip sc u x).mono (by decide),Turn.id lo⟩
  | cons reg more ih =>
    let v := after sc x (saveOne reg)
    obtain ⟨f,kept⟩ := saveOneRun reg sc lo
    have ub : ∀ i∈more,i≤68 := fun i m=>bound _ (.tail _ m)
    obtain ⟨y,r,z⟩ := ih ub f.next
    have eq : more.map v.index=more.map x.index := by
      apply List.map_congr_left
      intro i b
      have := ub _ b
      have ne : x.index 73≠73 := by omega
      simp only [v,saveOne,after,act,set_ne _ _ (Ne.symm ne)]
      rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
    change Turn v y _ at z
    rw [List.map_cons,←eq]
    exact ⟨y,((straight sc u x (saveOne reg)).seq r).mono (by
      change 2+(2*more.length+1)≤_;rw [List.length_cons];omega),
      ⟨f.join z.toEmit,fun i a b=>(z.read i a b).trans (kept i a b)⟩⟩

#print axioms depositRun
end PortStrips
