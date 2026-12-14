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


def includeAt (D : Job F P) (row : Bool) (i : Nat) : Prop :=
  i≠PortOrder.left D row ∧ i≠PortOrder.right D row ∧ i∈PortOrder.side D row
instance (D : Job F P) (row : Bool) (i : Nat) : Decidable (includeAt D row i) := by
  unfold includeAt;infer_instance

def rest (D : Job F P) (row : Bool) (k : Nat) :=
  (List.range k).filter (fun i=>decide (includeAt D row i))

theorem exactRest (D : Job F P) (row : Bool) : rest D row (span D.u)=tailList D row := by
  obtain ⟨nd,bound⟩ := exactRange D row
  rw [headEq] at nd
  obtain ⟨a₁,nd⟩ := List.nodup_cons.mp nd
  obtain ⟨a₂,nd⟩ := List.nodup_cons.mp nd
  have eq (i : Nat) : i∈rest D row (span D.u) ↔ i∈tailList D row := by
    rw [rest,List.mem_filter,decide_eq_true_eq,includeAt]
    constructor
    · rintro ⟨_,l,r,w⟩
      rw [headEq,List.mem_cons,List.mem_cons] at w
      exact (w.resolve_left l).resolve_left r
    intro m
    have w : i∈PortOrder.side D row := by rw [headEq];exact .tail _ (.tail _ m)
    exact ⟨bound w,fun b=>a₁ (.tail _ (b ▸ m)),fun b=>a₂ (b ▸ m),w⟩
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ l h=>False.elim (Nat.not_lt_of_ge (Nat.le_of_lt l) h))
    (List.pairwise_lt_range.filter _) (weakOrder D row)
    (ParityAcyclic.full nd (fun i m=>(eq i).mpr m)
      (FiveScanCost.capacity (List.nodup_range.filter _) (fun i m=>(eq i).mp m)))

def includeData (t : Table) (D : Job F P) (R : Nat) (row : Bool) (k : Nat) :=
  if includeAt D row k then three t D.u R k else []

theorem plusOne (t : Table) (D : Job F P) (R : Nat) (row : Bool) (k : Nat) :
    stream t D.u R (rest D row (k+1))=stream t D.u R (rest D row k)++includeData t D R row k := by
  simp only [rest,List.range_succ,List.filter_append,stream,List.flatMap_append]
  by_cases g : includeAt D row k <;> simp [includeData,g]

structure Cursor (t : Table) (D : Job F P) (R : Nat) (row : Bool)
    (x : Ctrl F P) (k : Nat) : Prop where
  now : x.index 63=k
  role : x.index 64=bank D.u.n R+k
  side : x.index 65=extent t D.u+k
  value : x.index 66=ptr (queueBase t D.u) k
  lane : x.index 68=tag row

def rawStep (row : Bool) := testRaw row ;;ₚ block PortOrder.walk

theorem rawStepRun (h : Tray t D R x) (z : Cursor t D R row x k)
    (lo : 100≤x.index 73) (small : k<span D.u) :
    ∃ y,Runs D.sc D.u (rawStep row) x y 22 ∧ Emit x y (includeData t D R row k) ∧
      Cursor t D R row y (k+1) := by
  obtain ⟨v,r,p⟩ := testRawRun D.sc D.u row lo
  simp only [triple,List.map_cons,List.map_nil,z.now,z.value,z.lane,z.side,z.role,h.first,h.second,
    h.lane row k small] at p
  have keep : Emit x v (includeData t D R row k) := p.toEmit
  refine ⟨_,r.seq (straight D.sc D.u v PortOrder.walk),?_,congrArg Nat.succ
    ((p.read _ (by decide) (by decide)).trans z.now),?_,?_,?_,
    (p.read _ (by decide) (by decide)).trans z.lane⟩
  · simp only [PortOrder.walk,after,act]
    repeat' apply Emit.set (ok:=by decide) (ne:=by decide)
    exact keep
  · change v.index 64+1=_
    rw [p.read 64 (by decide) (by decide),z.role];omega
  · change v.index 65+1=_
    rw [p.read 65 (by decide) (by decide),z.side];omega
  change v.index 66+2=_
  rw [p.read 66 (by decide) (by decide),z.value];unfold ptr;omega

#print axioms exactRest
#print axioms rawStepRun
end PortStrips
