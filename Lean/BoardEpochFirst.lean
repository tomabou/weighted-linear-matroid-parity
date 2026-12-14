import BoardEpochRound
import BoardEpochArrival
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



theorem firstCharts (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd)
    (cross : Nat) (right : Program) (reject ret : Nat) (gap tail : Program)
    {prior₀ : PortRosterBootPC.Ready a.tab price D orig}
    (h : Observed prior₀ δ x i j trees) (wide : 128≤header a.tab)
    (pc : x.pc=PortOrderPanel.resume a price)
    (margin : minimum a≤fuel) (deg : Nat) :
    ∃ y, ∃ b : Cycle F P, ∃ out r l m n,
      Segment (step (body a price reject ret (linked a price cross right) gap tail) D.sc D.u) x y n ∧
      n≤debit a D fuel deg (PortZeroBill.log prior₀) b.ledger ∧
      Found prior₀ b out y r l m cross ∧ PortEpoch.Complete D b := by
  obtain ⟨v,c,l,m,n,g,u,p,e,good,ext,sm,charts⟩ := entryCharts a price cross right reject ret gap tail h wide pc margin deg
  obtain ⟨y,b,out,r,i',j',w,run,pay,atEnd,last,budget,carried⟩ :=
    Node.runCharts a price (prefixAt a price cross) cross right reject ret gap tail e charts wide p good margin deg
  have prior := (PortZeroBill.saved prior₀).1
  have priceTag := debitAdd a D fuel deg prior e.valid last.toNode.valid ext budget
  have mono : size c.ledger≤size b.ledger := by
    unfold size
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add budget.edits.length_le
      budget.reads.length_le) budget.outer.length_le) budget.inner.length_le
  exact ⟨y,b,out,r,i',j',_,join g run,
    Nat.le_trans (by rw [Nat.add_comm];exact Nat.add_le_add u pay) priceTag,
    ⟨last,atEnd,extendMore ext budget,Nat.lt_of_lt_of_le sm mono⟩,carried⟩

#print axioms firstCharts

theorem Found.history {prior₀ : PortRosterBootPC.Ready t price D orig}
    (hit:Found prior₀ b s x r i j cross) (complete:PortEpoch.Complete D b) :
    ∃notes routes,PortEpoch.History D b notes routes :=
  complete.history hit.ready.state.circuit.phase.base

theorem Found.restartAt {prior₀ : PortRosterBootPC.Ready t price D orig}
    (hit:Found prior₀ b s x r i j cross) (complete:PortEpoch.Complete D b) :
    ∃notes routes,PortEpoch.History D b notes routes ∧
      (PortEpoch.contact b notes i j).Restart D.sc D.u routes ∧
      ParityDefect.defect ((PortEpoch.contact b notes i j).restarted D.u routes).desk.shelf.B
        (PortChart.Exit.graph D.u) + 4=D.u.m ∧
      PortEpoch.Unused t D.u (PortEpoch.contact b notes i j) D.d b.ledger s r b.log b.pool x := by
  obtain ⟨n,r,h⟩:=hit.history complete
  exact ⟨n,r,h,h.restart hit,h.remainder hit,h.unused hit⟩
#print axioms Found.restartAt

end PortStrips
