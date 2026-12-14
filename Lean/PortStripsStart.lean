import PortStripsAddresses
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


def openTray := commands indexTray ;;ₚ commands lastTray

theorem openTrayRun (f : Fixed t D R x) (plan : Plan t D.u R x (roster D) a)
    (wide : 128≤header t) :
    ∃ y,Runs D.sc D.u openTray x y (57*D.N+52) ∧ Untouched x y 10 96 ∧
      Tray t D R y ∧ y.index 73=slab D.u.n R 0 := by
  obtain ⟨v,r,q₀,m,h⟩ := indexTrayRun f
  let y := endAt v lastTray
  have q : Untouched x y 10 96 := by
    simp only [y,lastTray,endAt,Word.eval,jumped]
    repeat' apply touched (ok:=by decide)
    exact q₀
  obtain ⟨one,two,three,_⟩ := plan.geo wide
  change _+2*D.N≤extent t D.u at two
  change extent t D.u+D.N≤R at three
  refine ⟨y,(r.seq (commandsRun D.sc D.u v lastTray rfl)).mono ?_,q,
    ⟨m.raw,h.span,h.side,h.role,m.outAt,?_,?_,m.baseAt,?_,?_,by omega,three,?_⟩,m.here⟩
  · change 39*D.N+46+(1+(v.index 1*9+2+(1+(v.index 1*9+2+0))))≤_
    rw [h.dim];omega
  · change v.index 50+v.index 1*6=_
    rw [m.outAt,h.dim];unfold slab physical Job.N;omega
  · change v.index 50+v.index 1*6+v.index 1*6=_
    rw [m.outAt,h.dim];unfold slab physical Job.N;omega
  · intro row;cases row
    · exact h.low
    exact h.mate
  · intro row;cases row
    · exact h.next
    exact h.tip
  intro row i small
  have iN := Nat.lt_of_lt_of_le small D.dim
  rw [q.same _ (by omega),plan.encoded i iN]
  have no (r : i∈(PortPivot.phase2 D.u D.d).B) (c : i∈(PortPivot.phase2 D.u D.d).N) : False :=
    (List.pairwise_append.mp ((PortLaunch.partition D).nodup_iff.mp List.nodup_range)).2.2
      _ r _ c rfl
  unfold roster PortRoster.initial
  cases row <;> by_cases r : i∈(PortPivot.phase2 D.u D.d).B <;> by_cases c : i∈(PortPivot.phase2 D.u D.d).N <;>
    first | exact False.elim (no r c) | simp [tag,PortOrder.side,r,c,PortRoster.Slot.code]

#print axioms openTrayRun
end PortStrips
