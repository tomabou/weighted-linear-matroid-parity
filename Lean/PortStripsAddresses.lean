import PortStripsTrayBase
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


theorem touched (a : Untouched x y 10 96) (n : Nat) (ok : 10≤i ∧ i≤96) :
    Untouched x (setI y i n) 10 96 :=
  ⟨fun _ m=>(set_ne _ _ (by omega)).trans (a.same _ m),a.field,a.val,a.res⟩

def indexTray : List Word :=
  [.mov 23 39,.inc 23,.plus 23 41 1,.mov 62 36,.plus 62 1 32,.mov 50 62,
   .lit 12 8,.plus 50 12 1,
   .mov 73 50]
def lastTray : List Word := [.mov 52 50,.plus 52 1 6,.mov 56 52,.plus 56 1 6]


structure Pins (t : Table) (D : Job F P) (R : Nat) (x : Ctrl F P) : Prop where
  size : x.index 1=D.N
  baseAt : x.index 62=base D.u.n R
  outAt : x.index 50=slab D.u.n R 0
  raw : x.index 23=queueBase t D.u
  here : x.index 73=slab D.u.n R 0

theorem indexTrayRun (h : Fixed t D R x) :
    ∃ y,Runs D.sc D.u (commands indexTray) x y (39*D.N+46) ∧ Untouched x y 10 96 ∧
      Pins t D R y ∧ PortOrder.Fixed t D R y := by
  let y := endAt x indexTray
  have q : Untouched x y 10 96 := by
    simp only [y,indexTray,endAt,Word.eval,jumped]
    repeat' apply touched (ok:=by decide)
    exact Untouched.refl _ _ _
  have root : y.index 62=base D.u.n R := by
    change x.index 36+x.index 1*32=_
    rw [h.dim,h.root];unfold base physical Job.N;omega
  have near : y.index 50=slab D.u.n R 0 := by
    change y.index 62+8*1=_
    rw [root];simp [slab]
  refine ⟨y,(commandsRun D.sc D.u x indexTray rfl).mono ?_,q,⟨h.dim,root,near,?_,near⟩,
    ⟨⟨⟨h.dim,h.root,h.address,h.pairs,h.count,h.line,h.first,h.second,h.size⟩,
      h.span,h.side,h.role,h.start⟩,h.rows,h.cols,h.low,h.next,h.mate,h.tip⟩⟩
  · change 1+(1+(x.index 41*4+2+(1+(x.index 1*35+2+(1+(1+(34+(1+0))))))))≤_
    rw [h.count,h.dim]
    have : count D.u≤D.N := by have := D.cap;unfold Job.N;omega
    omega
  change x.index 39+1+x.index 41*1=_
  rw [h.address,h.count];unfold queueBase flags;omega

#print axioms indexTrayRun
end PortStrips
