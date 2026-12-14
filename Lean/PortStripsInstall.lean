import PortStripsPush
namespace PortStrips
open PortWorld
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key Word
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
open PortChart.Replay (many manyRun)

structure Triple (t : Table) (u : Input F P) (R i : Nat) (x : Ctrl F P) : Prop where
  baseAt : x.index 38=base u.n R
  fst : x.index 40=i
  snd : x.index 41=bank u.n R+i
  last : x.index 42=ptr (queueBase t u) i

def install (k : Nat) := (block [.mov 39 38] ;;ₚ many 39 (2*k)) ;;ₚ block lodge

theorem installRun (h : Strip t u R k xs x) (pos : 0<u.n) (lo : 128≤R) (cap : k<4)
    (right : x.index (headAt u.n R k+1)=slab u.n R (k+1))
    (room : xs.length<physical u.n) (sc : Scalars P) (start : Triple t u R i x) :
    ∃ y,Runs sc u (install k) x y 17 ∧ Fence u.n R x y ∧
      Strip t u R k (i::xs) y ∧ Triple t u R i y ∧
      (∀ k' ys,k'<4→k'≠k→Strip t u R k' ys x→Strip t u R k' ys y) ∧
      (∀ k',k'<4→y.index (headAt u.n R k'+1)=x.index (headAt u.n R k'+1)) := by
  let v := setI x 39 (x.index 38)
  let w := setI v 39 (v.index 39+2*k)
  have next : Runs sc u (block [.mov 39 38] ;;ₚ many 39 (2*k)) x w (1+2*k) :=
    (straight sc u x [.mov 39 38]).seq (manyRun sc u v 39 (2*k))
  have quiet : Quiet x w := ((Quiet.self x).set _ (i:=39) (by decide)).set _ (i:=39) (by decide)
  have high : 96<base u.n R := by unfold base;omega
  have copy : Preserved u.n R x w := fun _ a _=>quiet.keep _ (by omega)
  have e : Entry w (headAt u.n R k) i (bank u.n R+i) (ptr (queueBase t u) i) := by
    refine ⟨?_,start.fst,start.snd,start.last⟩
    change x.index 38+2*k=_
    rw [start.baseAt];rfl
  have written : ∀ j, w.index (headAt u.n R j+1)=x.index (headAt u.n R j+1) :=
    fun _=>quiet.keep _ (by unfold headAt;omega)
  obtain ⟨y,r,f,g,_,keep,bottom,highs⟩ := push (h.copy pos cap copy) pos lo cap
    ((written _).trans right) room sc e
  refine ⟨y,(next.seq r).mono (by omega),(Fence.ofQuiet quiet).trans f,g,?_,
    fun m l b n s=>bottom m l b n (s.copy pos b copy),
    fun m b=>(highs m b).trans (written m)⟩
  exact ⟨(keep 38 (by decide) (by omega)).trans start.baseAt,
    (keep 40 (by decide) (by omega)).trans start.fst,
    (keep 41 (by decide) (by omega)).trans start.snd,
    (keep 42 (by decide) (by omega)).trans start.last⟩

def raise := block [.inc 40,.inc 41,.inc 42,.inc 42]

theorem raiseRun (sc : Scalars P) (h : Triple t u R i x) (lo : 128≤R) :
    ∃ y, Runs sc u raise x y 4 ∧ Quiet x y ∧ Preserved u.n R x y ∧ Triple t u R (i+1) y := by
  let y := after sc x [.inc 40,.inc 41,.inc 42,.inc 42]
  have q : Quiet x y := ((((Quiet.self x).set _ (i:=40) (by decide)).set _ (i:=41)
    (by decide)).set _ (i:=42) (by decide)).set _ (i:=42) (by decide)
  refine ⟨y,straight sc u x [.inc 40,.inc 41,.inc 42,.inc 42],q,fun _ l _=>q.keep _ (by unfold base at l;omega),
    h.baseAt,congrArg Nat.succ h.fst,?_,?_⟩
  · change x.index 41+1=_
    rw [h.snd,Nat.add_assoc]
  change x.index 42+1+1=_
  rw [h.last]
  unfold ptr
  omega

#print axioms installRun
#print axioms raiseRun
end PortStrips
