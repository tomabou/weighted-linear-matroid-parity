import PortScanBoot
import PortWalkStart
import PortFreshSession
import PortLaunchArmed
import PortClipContact

/-! Reconstruct the current logical view after the chart moves. In
particular no old `Fresh.base` equality is transported across a flush.
We retain a prefix whose extent is independent of the new matrix
address, and only use the actual post-run buffer at the new address. -/
namespace PortScanArena
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical lines)
open PortFreshBank (top base cap Space before Loaded Meter Session)
open StencilPort (header)
open StencilStartup (directory)
open StencilRelink (Buffer)
open TensorBlocks (Table)
open FiveBound (width)
open PortPivot (phase2 Bid)
open PortRoster (Roster Layout Encoded)
open PortPrefix (Book)
open PortWalkPath (Prepared)
open PortRawPath (Resident)
open PortLedger (Record)
open BoardCalendar (Log)
open PortFreshPairs (queue)
open RollKernel (Recipe)

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {i j p n w N R : Nat} {s : FiveStore.Store F} {d : Bid} {L : Labels}
    {v : Book F P} {e : Record} {q : Log F P} {r : Roster} {xs B C : List Nat}

/-- Kept cells independent of structural scratch and value-sorting work. -/
structure Kept (t : Table) (u : Input F P) (x y : Ctrl F P) : Prop where
  alloc : x.index (header t+1)≤y.index (header t+1)
  keep : ∀ i, key t u.n≤i → i<top t u → y.index i=x.index i
  res : y.result=x.result

theorem Frame.kept (h : Frame t u x y) : Kept t u x y := ⟨h.alloc,h.keep,h.res⟩

theorem Kept.trans (h : Kept t u x y) (k : Kept t u y z) : Kept t u x z :=
  ⟨Nat.le_trans h.alloc k.alloc,fun i l r => (k.keep i l r).trans (h.keep i l r),k.res.trans h.res⟩

theorem order (t : Table) (u : Input F P) :
    key t u.n≤archive t u.n ∧ archive t u.n+6=flags t u.n ∧
    flags t u.n+ParityPriceDigits.count u=queueBase t u ∧
    queueBase t u+2*physical u.n=positions t u ∧
    positions t u+ParityPriceDigits.count u=extent t u ∧
    extent t u+physical u.n=base t u ∧ base t u<top t u :=
  ⟨by have := below t u;omega,rfl,rfl,rfl,rfl,rfl,by unfold top;omega⟩

theorem Kept.manifest (h : Kept t u x y) (m : Manifest t u d x) : Manifest t u d y := by
  have := order t u
  exact m.move (fun i lo hi => h.keep i (by omega) (by omega))

theorem Kept.layout (h : Kept t u x y) (m : Layout t u x)
    (dim : y.index (header t)=physical u.n) : Layout t u y := by
  have := order t u
  exact ⟨dim,(h.keep _ (by omega) (by omega)).trans m.pairs,m.small,Nat.le_trans m.room h.alloc⟩

theorem Kept.tracks (h : Kept t u x y) (m : Tracks t u L x) : Tracks t u L y := by
  have := order t u
  exact m.move (fun _ hi => h.keep _ (by omega) (by omega))
    (fun _ hi => h.keep _ (by omega) (by omega))

theorem Kept.encoded (h : Kept t u x y) (m : Encoded t u r x) : Encoded t u r y := by
  have := order t u
  intro i hi
  have g : i<physical u.n := hi
  exact (h.keep _ (by omega) (by omega)).trans (m i hi)

theorem Kept.space (h : Kept t u x y) (m : Space t u x)
    (dim : y.index (header t)=physical u.n) : Space t u y := by
  have := order t u
  exact ⟨h.layout m.toLayout dim,(h.keep _ (by omega) (by omega)).trans m.rank,
    Nat.le_trans m.high h.alloc,m.even,m.legal⟩

theorem Kept.loaded (h : Kept t u x y) (m : Loaded t u e q x xs)
    (dim : y.index (header t)=physical u.n) : Loaded t u e q y xs := by
  have := order t u
  exact ⟨h.space m.space dim,m.stored.keep (fun _ lo hi => h.keep _ (by omega) hi),m.stock⟩

variable [Field F] [DecidableEq F]

theorem Kept.resident (h : Kept t u x y) (m : Resident t u d L B C v s x r)
    (b : Buffer t s (physical u.n) (width u.n) (directory t u.n) (tape y)) :
    Resident t u d L B C v s y r :=
  ⟨⟨h.tracks m.banks.tracked,h.manifest m.banks.manifest,Nat.le_trans m.banks.room h.alloc⟩,
    b,m.old,h.res.trans m.empty,h.layout m.layout b.live.dim,h.encoded m.data,m.all⟩

theorem Kept.prepared (h : Kept t u x y) (m : Prepared t u d L v s x r q xs e)
    (b : Buffer t s (physical u.n) (width u.n) (directory t u.n) (tape y)) :
    Prepared t u d L v s y r q xs e :=
  ⟨h.resident m.resident b,h.loaded m.loaded b.live.dim,m.meter,m.matrix⟩

variable [IntModule P] [LE P]
omit [DecidableEq F] in
theorem Kept.session {I : Type} {A : I→Nat→F} {rs : List I} {E : List Nat}
    {f : ForestLine.Executable.Frontline F P} {sc : Scalars P}
    (h : Kept t u x y) (m : Session t u e sc A rs E q f x xs)
    (dim : y.index (header t)=physical u.n) :
    Session t u e sc A rs E q f y xs :=
  ⟨m.desk,m.armed,h.loaded m.ready dim,m.meter,m.cover,m.reverse⟩

#print axioms Kept.prepared
#print axioms Kept.session
end PortScanArena

