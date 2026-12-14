import BoardChronicleFirst
import PortChartGaugeFileBoot
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Adding the physical locator and file registry preserves the charged
node, including signs and the copied roots flag. -/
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

theorem endsBefore (n R : Nat) (pos : 0<n) :
    PortGauge.Trim.Yard.Files.tail (vault n R) (physical n) ≤ limit n R := by
  have lo : 64≤physical n:=by unfold physical;omega
  have e:=Nat.mul_le_mul_left (physical n) lo
  have x:=Nat.mul_le_mul_left (physical n)
    (Nat.le_mul_of_pos_right (physical n) (FiveBound.width_pos pos))
  unfold limit PortScanGrow.capacity PortScanGrow.factor vault PortGauge.Trim.Yard.Files.tail
  rw [Nat.mul_comm (width n) 1024,Nat.mul_left_comm (physical n) 1024,
    Nat.mul_left_comm (physical n) 1024]
  omega

theorem transport (h : Node t D R d S s x r A rs E c i j)
    (fr : BootFrame x y D.u.n R)
    (p : Plan t D.u R y r c.desk) (wide : 128≤header t) :
    Node t D R d S s y r A rs E c i j := by
  have sp:=PortGauge.Trim.Yard.Files.space D.positive (Nat.zero_le (physical D.u.n)) R
  have size:=sp.nonzero
  have hi:=sp.upper
  have tr : Protected t D.u R x y:=by
    refine ⟨?_,fun _ _=>congrFun fr.field _,fun i _ l=>fr.val i (by omega),fr.res⟩
    intro i l _ e
    rcases e with e|e
    · exact fr.low sp _ (by omega) (by omega)
    exact fr.high sp _ (Nat.le_trans (endsBefore _ _ D.positive) e)
  let old:=h.ready.state
  have aux:=old.circuit.keep tr (by
    intro i l k
    unfold mark at l k
    exact fr.low sp _ (by omega) (by omega))
  have b:=old.shape.board.copy (y:=y) (by
    intro i l k
    unfold base at l
    unfold output at k
    exact fr.low sp _ (by omega) (by omega))
  have signed:=fr.signed sp old.signed old.shape.panel.bound
  have win : pair y=pair x :=
    Prod.ext (fr.low sp 106 (by decide) (by omega)) (fr.low sp 107 (by decide) (by omega))
  exact ⟨⟨⟨aux,⟨p,b,old.shape.dir⟩,signed⟩,h.ready.clear,h.ready.owns,h.ready.invoice⟩,
    h.hit,win.trans h.win,h.moment⟩

#print axioms endsBefore
#print axioms transport
end Boot
end PortStrips

