import PortScanCarry

/-! Class sorting consumes part of the two-block exchange area, but
not the tracked positions, endpoint flags, live roster or free-pair
queue. Preserve precisely those intervals: deliberately no equality
on the bitmap scratch itself. -/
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


structure Masked (t : Table) (u : Input F P) (x y : Ctrl F P) : Prop where
  alloc : x.index (header t+1)≤y.index (header t+1)
  keep : ∀ i, key t u.n≤i → i<top t u → i<queueBase t u ∨ positions t u≤i →
    y.index i=x.index i
  res : y.result=x.result

theorem Kept.masked (h : Kept t u x y) : Masked t u x y :=
  ⟨h.alloc,fun i lo hi _=>h.keep i lo hi,h.res⟩

theorem Masked.trans (h : Masked t u x y) (k : Masked t u y z) : Masked t u x z :=
  ⟨Nat.le_trans h.alloc k.alloc,
    fun i l r u => (k.keep i l r u).trans (h.keep i l r u),k.res.trans h.res⟩

theorem Masked.manifest (h : Masked t u x y) (m : Manifest t u d x) : Manifest t u d y := by
  have := order t u
  exact m.move (fun i lo hi => h.keep i (by omega) (by omega) (by omega))

theorem Masked.layout (h : Masked t u x y) (m : Layout t u x)
    (dim : y.index (header t)=physical u.n) : Layout t u y := by
  have := order t u
  exact ⟨dim,(h.keep _ (by omega) (by omega) (by omega)).trans m.pairs,m.small,Nat.le_trans m.room h.alloc⟩

theorem Masked.tracks (h : Masked t u x y) (m : Tracks t u L x) : Tracks t u L y := by
  have := order t u
  exact m.move (fun _ hi => h.keep _ (by omega) (by omega) (by omega))
    (fun _ hi => h.keep _ (by omega) (by omega) (by omega))

theorem Masked.encoded (h : Masked t u x y) (m : Encoded t u r x) : Encoded t u r y := by
  have := order t u
  intro i hi
  have g : i<physical u.n := hi
  exact (h.keep _ (by omega) (by omega) (by omega)).trans (m i hi)

theorem Masked.space (h : Masked t u x y) (m : Space t u x)
    (dim : y.index (header t)=physical u.n) : Space t u y := by
  have := order t u
  exact ⟨h.layout m.toLayout dim,(h.keep _ (by omega) (by omega) (by omega)).trans m.rank,
    Nat.le_trans m.high h.alloc,m.even,m.legal⟩

theorem Masked.loaded (h : Masked t u x y) (m : Loaded t u e q x xs)
    (dim : y.index (header t)=physical u.n) : Loaded t u e q y xs := by
  have := order t u
  exact ⟨h.space m.space dim,m.stored.keep (fun _ lo hi => h.keep _ (by omega) hi (by omega)),m.stock⟩

variable [Field F] [DecidableEq F]

theorem Masked.resident (h : Masked t u x y) (m : Resident t u d L B C v s x r)
    (b : Buffer t s (physical u.n) (width u.n) (directory t u.n) (tape y)) :
    Resident t u d L B C v s y r :=
  ⟨⟨h.tracks m.banks.tracked,h.manifest m.banks.manifest,Nat.le_trans m.banks.room h.alloc⟩,
    b,m.old,h.res.trans m.empty,h.layout m.layout b.live.dim,h.encoded m.data,m.all⟩

theorem Masked.prepared (h : Masked t u x y) (m : Prepared t u d L v s x r q xs e)
    (b : Buffer t s (physical u.n) (width u.n) (directory t u.n) (tape y)) :
    Prepared t u d L v s y r q xs e :=
  ⟨h.resident m.resident b,h.loaded m.loaded b.live.dim,m.meter,m.matrix⟩

variable [IntModule P] [LE P]
omit [DecidableEq F] in
theorem Masked.session {I : Type} {A : I→Nat→F} {rs : List I} {E : List Nat}
    {f : ForestLine.Executable.Frontline F P} {sc : Scalars P}
    (h : Masked t u x y) (m : Session t u e sc A rs E q f x xs)
    (dim : y.index (header t)=physical u.n) :
    Session t u e sc A rs E q f y xs :=
  ⟨m.desk,m.armed,h.loaded m.ready dim,m.meter,m.cover,m.reverse⟩

#print axioms Masked.prepared
#print axioms Masked.session
end PortScanArena

