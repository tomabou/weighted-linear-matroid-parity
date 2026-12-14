import PortStripsRaw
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


def rawBegin (row : Bool) : List Atom :=
  [.lit 63 0,.mov 64 48,.mov 65 47,.mov 66 23,.lit 68 (tag row)]

def rawSweep (row : Bool) := block (rawBegin row) ;;ₚ loop (.le 46 63) (rawStep row)

theorem rawSweepRun (row : Bool) (h : Tray t D R x) (lo : R≤x.index 73) :
    ∃ y,Runs D.sc D.u (rawSweep row) x y (24*D.N+6) ∧
      Emit x y (stream t D.u R (tailList D row)) := by
  let I := fun k y => Emit x y (stream t D.u R (rest D row k)) ∧ Cursor t D R row y k
  have start : I 0 (after D.sc x (rawBegin row)) := by
    refine ⟨?_,rfl,h.rank,h.plane,h.raw,rfl⟩
    simp only [rawBegin,after,act]
    repeat' apply Emit.set (ok:=by decide) (ne:=by decide)
    exact Emit.id (by have := h.floor;have := h.below;omega)
  have testAt (k) (v : Ctrl F P) (p : I k v) :
      test v (.le 46 63) ↔ span D.u ≤ k := by
    rw [test,p.2.now,p.1.low (i:=46) (by decide) (by decide),h.limit]
  have step (k) (small : k<span D.u) (v) (p : I k v) :
      ¬test v (.le 46 63) ∧ ∃ y,Runs D.sc D.u (rawStep row) v y 22 ∧ I (k+1) y := by
    obtain ⟨y,r,b,d⟩ := rawStepRun (h.after p.1 lo) p.2 p.1.next small
    exact ⟨by rw [testAt k v p];omega,y,r,by rw [plusOne];exact p.1.join b,d⟩
  obtain ⟨y,r,q⟩ := iterate (n:=span D.u) I start step
    (fun v p=>(testAt _ _ p).mpr (Nat.le_refl _))
  rw [←exactRest]
  refine ⟨y,((straight D.sc D.u x (rawBegin row)).seq r).mono ?_,q.1⟩
  change 5+(span D.u*24+1)≤_
  have := D.dim;omega

def jumpHead (reg : Nat) : List Word :=
  [.mov 63 reg,.mov 64 48,.plus 64 reg 1,.mov 66 23,.plus 66 reg 2]

def oneHead (reg : Nat) := commands (jumpHead reg) ;;ₚ deposit triple

theorem oneHeadRun (h : Tray t D R x) (lo : R≤x.index 73)
    (register : 58≤reg ∧ reg≤61) (small : x.index reg<span D.u) :
    ∃ y,Runs D.sc D.u (oneHead reg) x y (9*D.N+14) ∧ Emit x y (three t D.u R (x.index reg)) := by
  have shape : reg=58 ∨ reg=59 ∨ reg=60 ∨ reg=61 := by omega
  have yes : (jumpHead reg).all Word.okay := by rcases shape with rfl|rfl|rfl|rfl <;> rfl
  let y := endAt x (jumpHead reg)
  have cost : PortOrder.price x (jumpHead reg)=1+(1+(x.index reg*4+2+(1+(x.index reg*5+2+0)))) := by
    rcases shape with rfl|rfl|rfl|rfl <;> rfl
  have f : Emit x y [] := by
    simp only [y,jumpHead,endAt,Word.eval,jumped]
    repeat' apply Emit.set (ok:=by decide) (ne:=by decide)
    exact Emit.id (by have := h.floor;have := h.below;omega)
  have q : y.index 63=x.index reg ∧ y.index 64=x.index 48+x.index reg*1 ∧
      y.index 66=x.index 23+x.index reg*2 := by
    rcases shape with rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl,rfl⟩
  obtain ⟨z,g,b⟩ := depositRun D.sc D.u triple (by simp [triple]) f.next
  have eq : triple.map y.index=three t D.u R (x.index reg) := by
    change [y.index 63,y.index 64,y.index 66]=_
    rw [q.1,q.2.1,q.2.2,h.rank,h.raw,Nat.mul_one,Nat.mul_comm (x.index reg) 2]
    rfl
  rw [eq] at b
  refine ⟨z,((commandsRun D.sc D.u x _ yes).seq g).mono ?_,f.before b.toEmit⟩
  rw [cost];have := D.dim;change _+7≤_;omega

def sideCode (row : Bool) := oneHead (firstReg row) ;;ₚ oneHead (secondReg row) ;;ₚ rawSweep row

theorem sideRun (row : Bool) (h : Tray t D R x) (lo : R≤x.index 73) :
    ∃ y,Runs D.sc D.u (sideCode row) x y (42*D.N+34) ∧ Emit x y (stream t D.u R (PortOrder.side D row)) := by
  obtain ⟨w₁,w₂⟩ := inRange D row
  obtain ⟨y,g,a⟩ := oneHeadRun (reg:=firstReg row) h lo (by cases row <;> decide)
    (by rw [h.first];exact w₁)
  have b := h.after a lo
  have safe : R≤y.index 73 := by rw [a.stop];omega
  obtain ⟨z,r,f⟩ := oneHeadRun (reg:=secondReg row) b safe (by cases row <;> decide)
    (by rw [b.second];exact w₂)
  obtain ⟨v,s,e⟩ := rawSweepRun row (b.after f safe) (by rw [f.stop];omega)
  rw [h.first] at a
  rw [b.second] at f
  rw [headEq]
  exact ⟨v,(g.seq (r.seq s)).mono (by omega),a.join (f.join e)⟩

#print axioms sideRun
end PortStrips
