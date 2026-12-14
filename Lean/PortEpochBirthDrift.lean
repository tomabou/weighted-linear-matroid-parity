import PortEpochBirthStash
import PortStripsMount
/-! Mounting and stashing may rewrite the ordered strips themselves,
    but all other persistent epoch evidence is transported. -/

namespace PortEpoch.Later.Selection
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key read
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Shelf)
open PortLaunch.Records (ptr)
open PortRole (bank Words)
open PeelArray (Block)
open PortScanTariff (packet)
open PortZero
open PortStrips
open PortRefresh (Plan Prices Filled)
open PortOwnerView (AwakeView)
open PortPrefix (Book)
open PortRoster (Roster)
open FiveStore (Store eval)
open FiveBound (width)
open ParityGuard (Role covered)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z v : Ctrl F P} {t : Table}
  {i j k n A B T R p X Y d₀ : Nat} {xs ys zs : List Nat} {a d : Desk F P}
  {V : Book F P} {s : Store F} {r : Roster} {ms ds : Nat→Option Nat}


open PortScanArena (Arena Protected mark)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (priceAt rootCell)
open PortChart.Exit (Books)
open PortArm.Donor (Tagged)
open PortRefresh (queue heap)
open PortDeadlineMerge (key)
variable {num past : Nat→Nat} {w : Books P}

open PortController (step program join)
open PortSplitPC (chunk)
variable {full start p₀ : Program} {quiet pi pp cross lag : Nat} {c : Cmd} {d₁:Check}
open PortOwnerView (Cached Fence)
open PortLedger (Record)
open BoardCalendar (Sample Log)
variable {E:Record} {label:Nat→Nat} {pts:List (Sample F P)} {l:Log F P}
  {g:Awake t sc u V x} {W:Book F P}
open RollKernel (Recipe)
open PortTracked (body)
variable {K fuel deg extra reject ret final : Nat} {price:Cmd} {mid gap tail site piStart crossStart:Program}
  {a₀:Recipe .rect (2*K) (4*K+1)}
open PortChart.Exit.Chronicle (command)
open PortEpoch.Physical.Recut (routine routineFee observed Printed ordinaryRun)
open PortClockShift (pair)
open ForestLine.Executable (Frontline Cutout)
variable {D:Record} {label':Nat→Nat} {f:Frontline F P} {cut:Cutout} {s₁ s₂:Store F} {p₁ p₂:Nat}

open PortGauge.Trim.Yard.Files (mirror)
open PortGauge.Trim.Yard.Files.Repair (Ready charged)
open PortSeat (handle depot table Locked Locator)
open PortChart.Exit.Reopen (bud)
open PortGauge.Reroll (control)
open PortEpoch.Physical.Reader.Clean (stripe)

variable {routes:Nat→List Nat}

structure Drift (t : Table) (u : Input F P) (R : Nat) (x y : Ctrl F P) : Prop where
  safe : Protected t u R x y
  keep : ∀i,R≤i→(i<PortStrips.base u.n R∨stop u.n R≤i)→
    (i<queue (physical u.n) R∨R+512*physical u.n≤i)→y.index i=x.index i
  val : y.value=x.value
  low : 128≤R
  fence : PortStrips.Fence u.n R x y

theorem drift (wide:128≤header t) (low:128≤R) (fr:PortStrips.Fence u.n R x y) :
    Drift t u R x y :=
  ⟨fr.protect wide,fun i l a _=>fr.keep i (by omega) a,fr.val,low,fr⟩

theorem Drift.vals (p:Drift t u R x y) (i:Nat) (_:10≤i)
    (_:i<heap (physical u.n) R ∨ R+512*physical u.n≤i) : y.value i=x.value i:=congrFun p.val _

theorem Drift.plan (h : Drift t u R x y) (b : Plan t u R x r a) (wide : 128≤header t) :
    Plan t u R y r a := by
  have m:=h.safe.mask b.arena
  have dim:=(h.safe.strong b.arena.above).2.1.trans b.space.dim
  have one:=(h.safe.idx 1 (by omega) (by have :=b.geo wide;omega) (by have :=b.geo wide;omega)).trans b.size
  have dir:=b.dir.copy (y:=y) (fun i l e=>h.keep _ (by unfold mark at l;omega)
    (by unfold mark at l;unfold stop;omega)
    (by unfold PortArm.limit mark at e;unfold queue;omega))
  have same : PortRole.Same u.n R x y:=by
    intro i lo hi;unfold bank at lo hi
    exact h.keep _ (by omega) (by unfold stop;omega) (by unfold queue;omega)
  refine ⟨h.safe.arena b.arena,m.space b.space dim,one,dir,m.encoded b.encoded,b.sides,
    b.clear,b.bound,b.words.copy same b.bound,?_⟩
  have geo:=b.geo wide
  intro i mi
  have :=b.bound _ mi
  rw [←b.prices _ mi]
  unfold PortDeadlineMerge.key ptr
  rw [h.vals _ (by omega) (by unfold heap;omega),h.vals _ (by omega) (by unfold heap;omega)]

theorem Drift.flags (h : Drift t u R x y) (p : Arena t u R x)
    {bid : PortPivot.Bid} {L : Labels} (b : PortBatchArchive.Banks t u bid L x) :
    PortBatchArchive.Banks t u bid L y := by
  have m:=h.safe.mask p
  exact ⟨m.tracks b.tracked,m.manifest b.manifest,Nat.le_trans b.room m.alloc⟩

theorem Drift.signed (h : Drift t u R x y) (b : Plan t u R x r a)
    (s₀ : PortShadow.Signed u.n R x a w) : PortShadow.Signed u.n R y a w := by
  have pos:=b.space.legal
  have lim:64≤physical u.n:=by unfold physical;omega
  intro i m
  have :=b.bound _ m
  rw [←s₀ _ m]
  unfold PortDeadlineMerge.key ptr PortShadow.base
  rw [h.vals _ (by omega) (by unfold heap;omega),h.vals _ (by omega) (by unfold heap;omega)]

theorem Drift.steady (m : Drift t u R x y) (pos : 0<u.n)
    (i : Nat) (lo : vault u.n R≤i) : y.index i=x.index i ∧ y.value i=x.value i := by
  have hi:=(PortGauge.Trim.Yard.facts pos).1
  have n:64≤physical u.n:=by unfold physical;omega
  unfold vault at lo
  exact ⟨m.keep i (by omega) (by unfold stop;omega) (by omega),
    m.vals i (by omega) (by omega)⟩

theorem Drift.file (m : Drift t u R x y) (wide : 128≤header t)
    (b : PortGauge.Trim.Yard.Files.Repair.Ready t u R x s r w d ds num past) : PortGauge.Trim.Yard.Files.Repair.Ready t u R y s r w d ds num past := by
  have q:=m.plan b.plan wide
  have pos:=Nat.lt_of_lt_of_le b.plan.space.legal.1 b.plan.space.legal.2
  have same:=m.steady pos
  have tags : Tagged (mark u.n R) (physical u.n) y ds:=by
    intro i l
    exact (m.keep _ (by unfold PortArm.Donor.bank mark;omega)
      (by unfold PortArm.Donor.bank mark stop;omega)
      (by unfold PortArm.Donor.bank mark queue;omega)).trans (b.tags i l)
  have fees : ∀k∈w.cs, PortGauge.Deck.value y (priceAt (vault u.n R) num k)=w.q k:=by
    intro k mk
    have a:=(b.bank.interval mk).1
    rw [←(b.bank.data k mk).fee, PortGauge.Deck.value,PortGauge.Deck.value,
      (same _ (by omega)).2,(same _ (by omega)).2]
  have n:=b.bank.space.nonzero
  have reg : ∀i,rootCell R (physical u.n)≤i→i≤rootCell R (physical u.n)+1→y.index i=x.index i:=by
    intro i l h
    unfold rootCell at l h
    exact m.keep _ (by omega) (by unfold stop;omega) (by unfold queue;omega)
  refine ⟨q,m.safe.buffer b.plan.arena b.live,tags,
    ⟨(reg _ (by omega) (by omega)).trans b.reg.base,
      (reg _ (by omega) (by omega)).trans b.reg.endAt⟩,
    charged b.bank.toHome ⟨rfl,fun _ _=>⟨rfl,rfl⟩⟩ (fun i l _=>(same i l).1) fees,
    b.bank.space,q.dir,b.bank.link,
    b.bank.keys.move (fun i l _=>(same _ (by unfold mirror at l;omega)).1)⟩


theorem Drift.cache (m:Drift t u R x y) (pos:0<u.n)
    (bound:∀k∈w.cs,(w.link k).1<physical u.n)
    (old:PortOwnerView.Cached x (physical u.n) R (vault u.n R) w) :
    PortOwnerView.Cached y (physical u.n) R (vault u.n R) w :=by
  refine PortOwnerView.Cached.keep (by unfold physical;omega) old bound ?_
  intro i lo
  obtain ⟨h,_,r⟩:=fencePin pos lo
  exact m.keep i (by omega) (by unfold stop;omega) r

theorem Drift.locked (m:Drift t u R x y) (pos:0<u.n)
    (bound:∀k∈w.cs,bud w k<physical u.n) (old:Locked x u.n R w routes) :
    Locked y u.n R w routes:=by
  have q:=old.transfer (y:=y) bound
    (fun i l _=>(m.steady pos i (by unfold handle at l;omega)).1)
    (fun i l _=>(m.steady pos i (by unfold depot at l;omega)).1)
  exact ⟨q.content,q.holds⟩

theorem Drift.deep (m:Drift t u R x y) (old:PortDeep.Exact u.n R x d w) :
    PortDeep.Exact u.n R y d w:=by
  intro i on
  rw [←old i on]
  unfold PortDeadlineMerge.key
  rw [m.val]

theorem Drift.loc (m:Drift t u R x y) (pos:0<u.n)
    (old:Locator x u.n R) : Locator y u.n R :=
  old.transport fun i lo _=>(m.steady pos i (by unfold table at lo;omega)).1

#print axioms Drift.file
#print axioms Drift.cache
#print axioms Drift.locked
end PortEpoch.Later.Selection

