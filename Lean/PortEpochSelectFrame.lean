import PortEpochSelectScope
import PortEpochResources
/-! The prior epoch's typed live records survive the redraw scratch,
temporary order arenas and the point probes. -/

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

structure Frame (t : Table) (u : Input F P) (R : Nat) (x y : Ctrl F P) : Prop where
  safe : Protected t u R x y
  keep : ∀i,R≤i→(i<output u.n R∨stop u.n R≤i)→
    (i<queue (physical u.n) R∨R+512*physical u.n≤i)→y.index i=x.index i
  vals : ∀i,10≤i→i<heap (physical u.n) R∨R+512*physical u.n≤i→y.value i=x.value i

theorem Frame.join (h : Frame t u R x y) (k : Frame t u R y z) : Frame t u R x z :=
  ⟨h.safe.trans k.safe,fun i a b c=>(k.keep i a b c).trans (h.keep i a b c),
    fun i a b=>(k.vals i a b).trans (h.vals i a b)⟩

theorem fromRedraw (h : PortRefresh.Frame t u R x y)
    (ar : Arena t u R x) (wide : 128≤header t) : Frame t u R x y := by
  have := PortRole.space ar wide
  have := PortScanArena.order t u
  exact ⟨h.exterior wide,fun i l _ a=>h.keep _ (by omega) (by omega) a,fun i _=>h.vals i⟩

theorem fromBridge (h : Bridge u.n R x y) (wide : 128≤header t) (lo : 128≤R) :
    Frame t u R x y :=
  ⟨h.protect wide,fun _ l b _=>h.keep _ (by omega) b,fun _ l _=>h.val _ l⟩

theorem Frame.plan (h : Frame t u R x y) (b : Plan t u R x r a) (wide : 128≤header t) :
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

theorem Frame.board (h : Frame t u R x y) (b : Board t u R a x) : Board t u R a y :=
  b.copy fun i l m=>h.keep i (by unfold base at l;omega) (.inl m)
    (by unfold output at m;unfold queue;omega)

theorem Frame.flags (h : Frame t u R x y) (p : Arena t u R x)
    {bid : PortPivot.Bid} {L : Labels} (b : PortBatchArchive.Banks t u bid L x) :
    PortBatchArchive.Banks t u bid L y := by
  have m:=h.safe.mask p
  exact ⟨m.tracks b.tracked,m.manifest b.manifest,Nat.le_trans b.room m.alloc⟩

theorem Frame.signed (h : Frame t u R x y) (b : Plan t u R x r a)
    (s₀ : PortShadow.Signed u.n R x a w) : PortShadow.Signed u.n R y a w := by
  have pos:=b.space.legal
  have lim:64≤physical u.n:=by unfold physical;omega
  intro i m
  have :=b.bound _ m
  rw [←s₀ _ m]
  unfold PortDeadlineMerge.key ptr PortShadow.base
  rw [h.vals _ (by omega) (by unfold heap;omega),h.vals _ (by omega) (by unfold heap;omega)]

#print axioms Frame.signed
end PortEpoch.Later.Selection

