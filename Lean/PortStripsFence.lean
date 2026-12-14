import PortStripsLoop
import PortShadowPCFuse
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

structure Fence (n R : Nat) (x y : Ctrl F P) : Prop where
  keep : ∀ i, i<10 ∨ 96<i → i<base n R ∨ stop n R≤i → y.index i=x.index i
  val : y.value=x.value
  field : ∀ i,3≤i→y.field i=x.field i
  res : y.result=x.result

theorem Fence.trans (h : Fence k R x y) (b : Fence k R y z) : Fence k R x z :=
  ⟨fun _ i j=>(b.keep _ i j).trans (h.keep _ i j),b.val.trans h.val,
    fun _ i=>(b.field _ i).trans (h.field _ i),b.res.trans h.res⟩

theorem Fence.ofQuiet (h : Quiet x y) : Fence k R x y :=
  ⟨fun _ i _=>h.keep _ (by omega),h.val,h.field,h.res⟩

theorem Fence.ofSlide (h : Untouched x y 10 96) : Fence k R x y :=
  ⟨fun _ i _=>h.same _ i,h.val,fun _ _=>congrFun h.field _,h.res⟩

theorem Fence.protect (h : Fence u.n R x y) (wide : 128≤header t) :
    Protected t u R x y := by
  have limit := PortRefresh.reserveBound u.n R
  unfold PortRefresh.clones at limit
  refine ⟨fun i hi _ band=>h.keep _ (by omega) ?_,h.field,fun _ _ _=>congrFun h.val _,h.res⟩
  unfold stop base
  omega

theorem Fence.circuit (h : Fence u.n R x y) (wide : 128≤header t)
    (old : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀) :
    Circuit t u R d S v s y r q xs archive sc A rs E f w z₀ := by
  have := PortRole.space old.arena wide
  apply old.keep (h.protect wide)
  intro i lo _
  unfold mark at lo
  exact h.keep _ (by omega) (by unfold stop;omega)

theorem Fence.panel (h : Fence u.n R x y) (wide : 128≤header t)
    (old : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀)
    (roles : Words u.n R x f.desk) (prices : Prices t u x f.desk) :
    Plan t u R y r f.desk := by
  have geo := (initial old roles prices).geo wide
  refine initial (h.circuit wide old) ?_ ?_
  · intro i m
    exact (h.keep _ (by unfold bank;omega) (by unfold bank stop;omega)).trans (roles _ m)
  intro i m
  rw [key,h.val]
  exact prices _ m

theorem Fence.pair (h : Fence u.n R x y) (hi : 128≤R) : pair y=pair x := by
  exact Prod.ext (h.keep 106 (by decide) (by unfold base;omega))
    (h.keep 107 (by decide) (by unfold base;omega))

#print axioms Fence.panel
end PortStrips
