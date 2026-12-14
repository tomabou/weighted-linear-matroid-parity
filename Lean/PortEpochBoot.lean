import PortEpochBootFrame
import PortArchiveStock
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The real cold path stores its PP test in two registers, constructs the
empty physical cap table and Locator, and branches using that stored test. -/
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

def keepFlag := block [.mov 70 18,.mov 71 11]
def startCmd (t : Table) := keepFlag ;;ₚ installBoot t

theorem startRun (wide : 128≤header t) (h : Node t D R d S s x r A rs E c i j)
    (none : c.purse.cs=[]) (bare : ∀ l,c.line.mark l=Option.none) (m : PortEpoch.Complete D c) :
    ∃ y,Runs D.sc D.u (startCmd t) x y (2+installFee D.u.n) ∧
      Node t D R d S s y r A rs E c i j ∧ Stock t D R s y r c ∧
      (test y (.le 70 71) ↔ test x (.le 18 11)) := by
  let a:=after D.sc x [.mov 70 18,.mov 71 11]
  have keep (i) (k : i≠70) (l : i≠71) : a.index i=x.index i:=by
    simp only [a,after,act]
    rw [set_ne _ _ l,set_ne _ _ k]
  have pre : Runs D.sc D.u keepFlag x a 2:=straight D.sc D.u x _
  have sp:=PortGauge.Trim.Yard.Files.space D.positive (Nat.zero_le (physical D.u.n)) R
  have size:=sp.nonzero
  have hold : Node t D R d S s a r A rs E c i j:=h.copy wide
    (.ofSlide ⟨fun i l=>keep i (by omega) (by omega),rfl,rfl,rfl⟩)
    (fun i l _=>keep i (by unfold base at l;omega) (by unfold base at l;omega))
  let e:=hold.ready.state
  obtain ⟨y,run,g,q,hooks⟩:=installBootRun D.sc e.shape.panel
    e.circuit.prepared.resident.buffer e.circuit.tags
    (by intro i _ j k;rw [bare] at k;contradiction) none
  refine ⟨y,pre.seq run,transport hold g q.plan wide,Stock.start q hooks none m,?_⟩
  rw [test,g.low sp 70 (by decide) (by omega),g.low sp 71 (by decide) (by omega)]
  exact Iff.rfl

def lead (t : Table) := PortStrips.lead t ;;ₚ startCmd t

theorem leadTie (wide : 128≤header t) (h : PortOrder.Observed boot δ x i j trees) :
    ∃ y b i' j' v, Runs D.sc D.u (lead t) x y
      (leadFee t D (PortZeroBill.log boot) b.ledger+(2+installFee D.u.n)) ∧
      Reach t D (orig.index 2) D.d (labels D) (start D) v (roster D)
        (normalized D.u) D.u.rows (ends (ordinary D.u ++ units D.u)) b (PortZeroBill.log boot) i' j' ∧
      Node t D (orig.index 2) D.d (labels D) (start D) y (roster D)
        (normalized D.u) D.u.rows (ends (ordinary D.u ++ units D.u)) b i' j' ∧
      Good b.ledger (b.now D) ∧ PortEpoch.Tied D b ∧
      Stock t D (orig.index 2) (start D) y (roster D) b ∧
      (test y (.le 70 71) ↔ b.desk.ancestorAt i'≠b.desk.ancestorAt j') := by
  obtain ⟨v,b,l,m,e,n,f,ok⟩:=PortAtlas.chartsFirst wide h
  obtain ⟨z,u,pre,g⟩:=place n f wide
  obtain ⟨y,k,r,test⟩:=pre.testRoots wide
  have blank:=n.atHit.toPanel.blank
  obtain ⟨y',p,r',st,flag⟩:=startRun wide r blank n.atHit.toPanel.bare ok
  exact ⟨y',b,l,m,y,(e.seq (u.seq k)).seq p,⟨r,test,n.valid,n.grows,n.size,n.whole,f.edits,f.reads⟩,
    r',g,⟨ok,PortChart.Exit.Chronicle.cold blank⟩,st,flag.trans test⟩

#print axioms startRun
#print axioms leadTie
end Boot
end PortStrips

