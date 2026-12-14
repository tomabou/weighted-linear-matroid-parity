import PortStripsLink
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

def space (z : Record) := 2*edge z+created z
def Good (v : PortPrefix.Book F P) (z : Record) :=
  adds v.log.edits≤space z ∧ forced v.log.edits=0 ∧ v.log.queries=[]

theorem capacity (g : Nat) (ls : PortPulse.Calls) :
    space (waiting g ls)=space (book g ls) := by
  simp [space,edge,absorbed,expanded,created,waiting,book,PortLedger.Record.localEvents,
    pause,Outside.create,Outside.sons,PortLedger.born,PortLedger.children]

theorem sameCap (D : Job F P) (c : Cycle F P) (i j : Nat) :
    space ((c.wake i j).now D)=space (c.now D) := by
  unfold Cycle.now PortClip.pending
  rw [capacity,capacity]
  simp [space,edge,absorbed,expanded,created,book,PortLedger.Record.localEvents,
    Cycle.wake,wakeAt,discover,Outside.create,Outside.sons,PortLedger.born,PortLedger.children]

theorem ordered (D : Job F P) (c : Cycle F P) :
    space (c.now D)=space (c.old D) := capacity _ _

theorem noop (bs : List Batch) :
    adds (bs.map (PortCue.opcode F))=0 ∧ forced (bs.map (PortCue.opcode F))=0 := by
  induction bs with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih =>
    change credit (PortCue.opcode F b)+adds (bs.map (PortCue.opcode F))=0 ∧
      force (PortCue.opcode F b)+forced (bs.map (PortCue.opcode F))=0
    rw [ih.1,ih.2,(PortCue.neutral (F:=F) b).2.2.1,(PortCue.neutral (F:=F) b).2.2.2]
    exact ⟨rfl,rfl⟩

theorem noManual (ds : List Nat) : forced (ops F ds)=0 := by
  induction ds with
  | nil => rfl
  | cons i ds ih => change 0+(0+forced (ops F ds))=0;rw [ih]

theorem noForce (mark : credit o=1) : force o=0 := by
  cases o <;> first | rfl | contradiction

theorem add (xs ys : List (FiveStore.Op F)) :
    adds (xs++ys)=adds xs+adds ys ∧ forced (xs++ys)=forced xs+forced ys := by
  simp only [adds,forced,List.map_append,List.sum_append_nat,and_self]

theorem booked (u : Input F P) (c : Cycle F P) (i j k : Nat) {o : FiveStore.Op F}
    (mark : credit o=1) (ι γ : Nat) :
    let v := bookAt u c i j k o ι γ
    adds v.log.edits=adds c.ledger.log.edits+1+2*(released u c.line i j).length ∧
      forced v.log.edits=forced c.ledger.log.edits := by
  intro v
  simp only [v,sweptBook,PortCue.append,retired,PortClip.append,
    (add _ _).1,(add _ _).2,(noop _).1,(noop _).2,PortPulseRetire.credits,noManual,Nat.add_zero]
  have eq : adds [o]=1 := by change credit o+0=1; exact mark
  have zero : forced [o]=0 := by change force o+0=0;exact noForce mark
  rw [eq,zero,Nat.add_zero]
  exact ⟨rfl,rfl⟩

theorem Node.bill (h : Node t D R d S s x r A rs E c i j)
    (same : c.desk.ancestorAt i=c.desk.ancestorAt j)
    (prior : Good c.ledger (c.now D)) (mark : credit o=1) (ι γ k : Nat) :
    Good (bookAt D.u c i j k o ι γ) (pending D.u (branchAt D.u c i j)) := by
  let a := h.meeting same
  obtain ⟨_,one,_,cost⟩ := a.names.event a.phase a.clear a.hit a.same
  have le := arity c.line.mark ((c.line.desk.indexedFork i j).keys c.line.desk.s.g.block) (physical D.u.n)
  unfold PortFreshPairs.demand at one
  have grow : created (book (lines D.u.m D.u.n) (branchAt D.u c i j).calls) =
      created (c.now D)+1 := by
    change created (book _ _)+0=created (waiting _ _)+0+1 at one
    exact one
  obtain ⟨price,free⟩ := booked D.u c i j k mark ι γ
  refine ⟨?_,free.trans prior.2.1,prior.2.2⟩
  rw [PortClip.pending,capacity,space,grow,price]
  have pre := prior.1
  unfold space at pre
  unfold branchAt Cycle.now PortClip.pending Cycle.desk at *
  unfold PortClip.released
  omega

#print axioms Node.bill
end PortStrips
