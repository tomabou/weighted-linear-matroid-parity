import PortStripsStream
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


def edgeAt (n R k m : Nat) := slab n R k+3*m
structure Fill (t : Table) (D : Job F P) (R : Nat) (row : Bool) (x y : Ctrl F P) : Prop where
  tray : Tray t D R y
  stuffed : Block y.index (slab D.u.n R (side row)) (stream t D.u R (PortOrder.side D row))
  written : y.index 73=edgeAt D.u.n R (side row) (PortOrder.side D row).length
  endAt : y.index 73≤slab D.u.n R (side row+1)
  kept : ∀ i,spare i → i<slab D.u.n R (side row) ∨ slab D.u.n R (side row+1)≤i → y.index i=x.index i
  frame : Fence D.u.n R x y

theorem fillRun (row : Bool) (h : Tray t D R x) (atPos : x.index 73=slab D.u.n R (side row)) :
    ∃ y,Runs D.sc D.u (sideCode row) x y (42*D.N+34) ∧ Fill t D R row x y := by
  have low : R≤x.index 73 := by rw [atPos];unfold slab base;omega
  obtain ⟨y,c,w⟩ := sideRun row h low
  have eq := w.stop
  rw [atPos,len] at eq
  have small : (PortOrder.side D row).length≤D.N := by
    obtain ⟨nd,sub⟩ := exactRange D row
    exact Nat.le_trans (FiveScanCost.capacity nd sub) (by rw [List.length_range];exact D.dim)
  have le : y.index 73≤slab D.u.n R (side row+1) := by
    rw [eq,slab,slab,Nat.mul_add,Nat.mul_one]
    change _+_≤_+(_+3*D.N)
    omega
  have bounds := slabBounds (R:=R) D.positive (k:=side row) (by cases row <;> decide)
  refine ⟨y,c,h.after w low,atPos ▸ w.slots,eq,le,
    fun i f g=>w.same i f (by omega),?_,w.val,fun _ _=>congrFun w.field _,w.res⟩
  intro i l g
  apply w.same i (by unfold spare;omega)
  unfold stop at g
  unfold output at bounds
  omega

def swapTrack : List Atom := [.mov 51 73,.mov 73 52]

theorem bothRun (h : Tray t D R x) (atPos : x.index 73=slab D.u.n R 0) :
    ∃ y,Runs D.sc D.u (sideCode false ;;ₚ block swapTrack ;;ₚ sideCode true) x y (84*D.N+70) ∧
      Fence D.u.n R x y ∧ Tray t D R y ∧
      Block y.index (slab D.u.n R 0) (stream t D.u R (PortOrder.side D false)) ∧
      Block y.index (slab D.u.n R 2) (stream t D.u R (PortOrder.side D true)) ∧
      y.index 51=edgeAt D.u.n R 0 (PortOrder.side D false).length ∧
      y.index 73=edgeAt D.u.n R 2 (PortOrder.side D true).length ∧
      y.index 51≤slab D.u.n R 1 ∧ y.index 73≤slab D.u.n R 3 := by
  obtain ⟨v,run₀,f⟩ := fillRun false h atPos
  let w := after D.sc v swapTrack
  have q : Quiet v w := ((Quiet.self _).set _ (i:=51) (by decide)).set _ (i:=73) (by decide)
  have g : Tray t D R w := f.tray.move (fun _ _ n _ a _=>
    (set_ne _ _ (by omega)).trans (set_ne _ _ n))
  obtain ⟨y,run₁,j⟩ := fillRun true g f.tray.mid
  have endB := f.endAt
  have old := f.written
  change v.index 73≤slab D.u.n R 1 at endB
  change v.index 73=edgeAt D.u.n R 0 (PortOrder.side D false).length at old
  have middle : y.index 51=v.index 73 :=
    j.kept _ (by decide) (by have := h.floor;have := h.below;unfold slab base;omega)
  refine ⟨y,(run₀.seq ((straight D.sc D.u v swapTrack).seq run₁)).mono
    (by change 42*D.N+34+(2+(42*D.N+34))≤_;omega),
    (f.frame.trans (Fence.ofQuiet q)).trans j.frame,j.tray,?_,j.stuffed,middle.trans old,
    j.written,middle.symm ▸ endB,j.endAt⟩
  apply f.stuffed.copy
  rw [len]
  intro i lo hi
  have := h.floor
  have := h.below
  change slab D.u.n R 0≤i at lo
  change i<slab D.u.n R 0+_ at hi
  unfold edgeAt at old
  unfold slab base at *
  rw [j.kept i (by unfold spare;omega) (by left;change i<slab D.u.n R 2;unfold slab base;omega)]
  exact q.keep i (by omega)

#print axioms bothRun
end PortStrips
