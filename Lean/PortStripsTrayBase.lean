import PortStripsExclude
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


structure Tray (t : Table) (D : Job F P) (R : Nat) (x : Ctrl F P) : Prop where
  raw : x.index 23=queueBase t D.u
  limit : x.index 46=span D.u
  plane : x.index 47=extent t D.u
  rank : x.index 48=bank D.u.n R
  lo : x.index 50=slab D.u.n R 0
  mid : x.index 52=slab D.u.n R 2
  upper : x.index 56=slab D.u.n R 4
  anchor : x.index 62=base D.u.n R
  first : ∀ r,x.index (firstReg r)=PortOrder.left D r
  second : ∀ r,x.index (secondReg r)=PortOrder.right D r
  floor : 100≤extent t D.u
  below : extent t D.u+D.N≤R
  lane : ∀ row i,i<span D.u → (tag row=x.index (extent t D.u+i) ↔ i∈PortOrder.side D row)

theorem Tray.move (h : Tray t D R x) (keep : ∀ i, i≠11 → i≠51 → i≠55 →
    i<63 ∨ 76<i → i<R ∨ i<100 → y.index i=x.index i) : Tray t D R y := by
  have e (i) (a : i<63) (b : i≠11) (c : i≠51) (d : i≠55) := keep i b c d (.inl a) (.inr (by omega))
  refine ⟨(e _ (by decide) (by decide) (by decide) (by decide)).trans h.raw,
    (e _ (by decide) (by decide) (by decide) (by decide)).trans h.limit,
    (e _ (by decide) (by decide) (by decide) (by decide)).trans h.plane,
    (e _ (by decide) (by decide) (by decide) (by decide)).trans h.rank,
    (e _ (by decide) (by decide) (by decide) (by decide)).trans h.lo,
    (e _ (by decide) (by decide) (by decide) (by decide)).trans h.mid,
    (e _ (by decide) (by decide) (by decide) (by decide)).trans h.upper,
    (e _ (by decide) (by decide) (by decide) (by decide)).trans h.anchor,
    ?_,?_,h.floor,h.below,?_⟩
  · intro r;rw [←h.first];cases r <;> apply e <;> decide
  · intro r;rw [←h.second];cases r <;> apply e <;> decide
  intro row i less
  have := h.floor
  have := h.below
  have := D.dim
  rw [keep _ (by omega) (by omega) (by omega) (by omega) (by omega)]
  exact h.lane row i less

theorem Tray.after (h : Tray t D R x) (g : Emit x y data) (low : R≤x.index 73) :
    Tray t D R y := by
  have := g.high
  exact h.move (fun i ne _ _ f r=>g.same i ⟨ne,f⟩ (by omega))

#print axioms Tray.after
end PortStrips
