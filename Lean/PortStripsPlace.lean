import PortStripsClose
import PortStripsStart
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


def layTray := openTray ;;ₚ (sideCode false ;;ₚ block swapTrack ;;ₚ sideCode true) ;;ₚ close

theorem layTrayRun (f : Fixed t D R x) (plan : Plan t D.u R x (roster D) a)
    (wide : 128≤header t) (order : PortOrder.Order D a)
    (emptyR : a.shelf.D=[]) (emptyC : a.shelf.E=[]) :
    ∃ y,Runs D.sc D.u layTray x y (141*D.N+141) ∧
      Fence D.u.n R x y ∧ Board t D.u R a y := by
  obtain ⟨v,r,w,h,l₀⟩ := openTrayRun f plan wide
  obtain ⟨z,s,g,m,j,k,e₁,e₂,c₁,c₂⟩ := bothRun h l₀
  obtain ⟨y,p,b,head,safe⟩ := closeRun m e₁ e₂
  obtain ⟨i₀,i₁,i₂,i₃,i₄,i₅,i₆,i₇⟩ := headers head
  have row : PortOrder.side D false=a.shelf.B := by
    exact order.rows.symm.trans (by change a.shelf.B++a.shelf.D=_;rw [emptyR,List.append_nil])
  have col : PortOrder.side D true=a.shelf.N := by
    exact order.cols.symm.trans (by change a.shelf.N++a.shelf.E=_;rw [emptyC,List.append_nil])
  rw [row] at j e₁ i₁
  rw [col] at k e₂ i₅
  rw [e₁] at c₁
  rw [e₂] at c₂
  refine ⟨_,(r.seq (s.seq p)).mono (by omega),((Fence.ofSlide w).trans g).trans b,D.positive,
    ?_,?_,?_,?_,i₃,i₇⟩
  · change Strip _ _ _ 0 a.shelf.B _
    refine ⟨Nat.le_of_eq i₀.symm,Nat.le_trans (Nat.le_of_eq i₁) c₁,?_,?_⟩
    · change y.index (base D.u.n R+1)=y.index (base D.u.n R)+_
      rw [i₀,i₁];rfl
    change Block y.index (y.index (base D.u.n R)) _
    rw [i₀];exact j.copy (fun i l _=>safe i (by unfold slab at l;omega))
  · rw [emptyR]
    exact ⟨by change slab D.u.n R 1≤y.index (base D.u.n R+2);rw [i₂];unfold slab;omega,
      Nat.le_of_eq i₃, i₃.trans i₂.symm,trivial⟩
  · refine ⟨Nat.le_of_eq i₄.symm,Nat.le_trans (Nat.le_of_eq i₅) c₂,?_,?_⟩
    · change y.index (base D.u.n R+5)=y.index (base D.u.n R+4)+_
      rw [i₄,i₅];rfl
    change Block y.index (y.index (base D.u.n R+4)) _
    rw [i₄];exact k.copy (fun i l _=>safe i (by unfold slab at l;omega))
  rw [emptyC]
  exact ⟨by change slab D.u.n R 3≤y.index (base D.u.n R+6);rw [i₆];unfold slab;omega,
    Nat.le_of_eq i₇, i₇.trans i₆.symm,trivial⟩

#print axioms layTrayRun
end PortStrips
