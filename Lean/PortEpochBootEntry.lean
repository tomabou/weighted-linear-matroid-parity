import PortEpochBoot
import PortEpochRoute
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Fall through on the same-root arm; use the independent first-period
allowance to pay for the one-time physical archive setup. -/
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

open PortOrder (Observed)
section Layout
variable (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd)
  (cross : Nat) (right : Program)

def nextPC := beginAt a price (PortOrderProgram.left a price)+(lead a.tab).size+2

def entryBlock := chunk (beginAt a price (PortOrderProgram.left a price)) (lead a.tab)
  (.le 70 71) cross (nextPC a price)

def prefixAt := PortOrderProgram.left a price ++ entryBlock a price cross
def suffixAt := entryBlock a price cross ++ PortEpochRoute.more a price (prefixAt a price cross) cross right

def linked := PortEpochRoute.junction a price (prefixAt a price cross) cross right

private theorem address (l : Program) (c : Cmd) (next : Nat) :
    beginAt a price l+c.size+2 =
      PortEpochRoute.inlet a price (l ++ chunk (beginAt a price l) c (.le 70 71) cross next) := by
  simp only [PortEpochRoute.inlet,beginAt,List.length_append,chunk,Cmd.length,
    List.length_cons,List.length_nil,Nat.add_assoc]

theorem nextEq : nextPC a price=PortEpochRoute.inlet a price (prefixAt a price cross) :=
  address a price cross (PortOrderProgram.left a price) (lead a.tab) (nextPC a price)

theorem linkedEq : PortSplitPC.install a price (PortOrderProgram.left a price)
    (lead a.tab) (.le 70 71) cross (nextPC a price)
    (PortEpochRoute.more a price (prefixAt a price cross) cross right)=linked a price cross right := by
  rw [PortSplitPC.install,linked,PortEpochRoute.junction,prefixAt,entryBlock]

theorem routeEq : PortLaneColdLaunch.middle a price (PortOrderPanel.lead a price ++
    suffixAt a price cross right)=linked a price cross right := by
  simp only [PortLaneColdLaunch.middle,linked,PortEpochRoute.junction,prefixAt,suffixAt,PortOrderProgram.left,
    List.append_assoc]

end Layout

theorem entryTie (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd)
    (cross : Nat) (right : Program) (reject ret : Nat) (gap tail : Program)
    {prior₀ : PortRosterBootPC.Ready a.tab price D orig}
    (h : Observed prior₀ δ x i j trees) (wide : 128≤header a.tab)
    (pc : x.pc=PortOrderPanel.resume a price)
    (margin : minimum a≤fuel) (deg : Nat) :
    ∃ y, ∃ b : Cycle F P, ∃ i' j' n,
      Segment (step (body a price reject ret (linked a price cross right) gap tail) D.sc D.u) x y n ∧
      n≤(2+installFee D.u.n)+debit a D fuel deg (PortZeroBill.log prior₀) b.ledger ∧
      y.pc=PortEpochRoute.land b.line i' j' (PortEpochRoute.inlet a price (prefixAt a price cross)) cross ∧
      Node a.tab D (orig.index 2) D.d (labels D) (start D) y (roster D)
        (normalized D.u) D.u.rows (ends (ordinary D.u ++ units D.u)) b i' j' ∧
      Good b.ledger (b.now D) ∧ Extends (PortZeroBill.log prior₀) b.ledger ∧
      size (PortZeroBill.log prior₀)<size b.ledger ∧ PortEpoch.Tied D b ∧
      Stock a.tab D (orig.index 2) (start D) y (roster D) b := by
  obtain ⟨v,b,l,m,_,run,out,node,g,tied,stock,flag⟩ := leadTie wide h
  have trueEdge : test v (.le 70 71) → PortEpochRoute.land b.line l m (nextPC a price) cross=cross := by
    intro e
    simp only [PortEpochRoute.land,flag.mp e,↓reduceIte]
  have falseEdge : ¬test v (.le 70 71) → PortEpochRoute.land b.line l m (nextPC a price) cross=nextPC a price := by
    intro e
    have p : b.desk.ancestorAt l=b.desk.ancestorAt m := Decidable.of_not_not (mt flag.mpr e)
    simp only [PortEpochRoute.land,p,↓reduceIte]
  obtain ⟨n,w,k⟩ := PortSplitPC.segment a price reject ret cross (nextPC a price)
    (PortOrderProgram.left a price) (PortEpochRoute.more a price (prefixAt a price cross) cross right)
    gap tail (.le 70 71) run (pc.trans (PortOrderProgram.entry a price).symm) _ trueEdge falseEdge
  rw [linkedEq] at w
  have fees:=entryPay a (c:=b) out.whole margin deg
  exact ⟨_,b,l,m,n,w,by omega,
    by rw [←nextEq];rfl,node.relocate wide _,g,out.grows,out.size,tied,stock.jump _⟩


#print axioms entryTie
end Boot
end PortStrips

