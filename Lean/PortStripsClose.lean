import PortStripsFill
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


def headList : List Nat := [50,51,52,52,52,55,56,56]
def headerWords (n R m l : Nat) : List Nat :=
  [slab n R 0,edgeAt n R 0 m,slab n R 2,slab n R 2,slab n R 2,edgeAt n R 2 l,slab n R 4,slab n R 4]

def moveFinal : List Atom := [.mov 55 73,.mov 73 62]
def close := block moveFinal ;;ₚ deposit headList

theorem closeRun (h : Tray t D R x) (first : x.index 51=edgeAt D.u.n R 0 n)
    (last : x.index 73=edgeAt D.u.n R 2 l) :
    ∃ y,Runs D.sc D.u close x y 19 ∧ Fence D.u.n R x y ∧
      Block y.index (base D.u.n R) (headerWords D.u.n R n l) ∧
      ∀ i,base D.u.n R+8≤i → y.index i=x.index i := by
  let v := after D.sc x moveFinal
  have q : Quiet x v := ((Quiet.self _).set _ (i:=55) (by decide)).set _ (i:=73) (by decide)
  have ptr : v.index 73=base D.u.n R := h.anchor
  have lo : 100≤v.index 73 := by rw [ptr];have := h.floor; have := h.below;unfold base;omega
  obtain ⟨y,run,w⟩ := depositRun D.sc D.u headList (by simp [headList]) lo
  have full : headList.map v.index=headerWords D.u.n R n l := by
    change [x.index 50,x.index 51,x.index 52,x.index 52,x.index 52,x.index 73,
      x.index 56,x.index 56]=_
    rw [h.lo,first,h.mid,last,h.upper]
    rfl
  rw [full] at w
  have stop : y.index 73=base D.u.n R+8 := w.stop.trans (congrArg (·+8) ptr)
  have b := w.slots
  rw [ptr] at b
  have high : 100≤base D.u.n R := ptr ▸ lo
  refine ⟨_,(straight D.sc D.u x moveFinal).seq run,?_,b,?_⟩
  · refine (Fence.ofQuiet q).trans ⟨?_,w.val,fun _ _=>congrFun w.field _,w.res⟩
    intro i a c
    have pos := D.positive
    apply w.same _ (by unfold spare;omega)
    rw [ptr,stop]
    unfold PortStrips.stop base physical at c
    unfold base physical;omega
  intro i a
  exact (w.same i (by unfold spare;omega) (by omega)).trans (q.keep _ (by omega))

theorem headers (h : Block x.index (base n R) (headerWords n R p l)) :
    x.index (base n R)=slab n R 0 ∧ x.index (base n R+1)=edgeAt n R 0 p ∧
    x.index (base n R+2)=slab n R 2 ∧ x.index (base n R+3)=slab n R 2 ∧
    x.index (base n R+4)=slab n R 2 ∧ x.index (base n R+5)=edgeAt n R 2 l ∧
    x.index (base n R+6)=slab n R 4 ∧ x.index (base n R+7)=slab n R 4 :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1⟩

#print axioms closeRun
end PortStrips
