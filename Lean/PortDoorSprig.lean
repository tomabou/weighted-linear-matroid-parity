import PortChartRecutPrimed
import PortGrowthRecord
namespace PortEpoch.Physical.Recut
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun Arena limit mark)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live)
open PortFreshBank (top)
open ForestLine.Executable (Desk Book Frontline Cutout trim Fork Shelf)
open ParitySenderTrack (Way start finish)
open PortOwnerView (AwakeView)
open PortArm (Directory Marked)
open PortArm.Stack (Journey Rise Sound Result)
open ParityUnits (Units)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {t : Table} {u : Input F P} {x y z : Ctrl F P}
  {N T R r k i j p q t₀ b₀ : Nat} {s s₁ s₂ : Store F}
  {a d : Desk F P} {ms ds:Nat→Option Nat} {b : Units a.s.g Nat}
  {c:Cutout} {xs ys zs:List Nat} {sc:Scalars P}

open PortRoster (Roster Encoded Shows)
open PortFreshBank (Space Stored)
open PortScanArena (Masked Protected Guard)
open PortArm.Donor (Tagged Parcel)
open PortClip (BatchFrame)
open ForestLine.Executable.Desk (Response)
variable {rr:Roster} {K:Nat} {A : Recipe .rect (2*K) (4*K+1)}

open PortGrowth (Trail fixed place)
open PortSeat (Locator)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files.Repair (Registry)
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]


theorem Bundle.sprig (o:Bundle a d ms ds b i j c)
    (sc:Scalars P) (h:Primed t u R x s rr a d ds c k xs)
    (reg:Registry x (physical u.n) R (vault u.n R) p)
    (loc:Locator x u.n R) (wide:128≤header t) (ps:a.shelf.Sparse)
    (size:2*k+1<physical u.n) (shown:Shows (physical u.n) rr false a.shelf.rows a.shelf.cols)
    (bound:∀i∈a.shelf.axes,i<physical u.n) (st:d.s.before c=some r)
    (fr:a.shelf.Fresh (a.tag c (2*k) (2*k+1))) :
    ∃y,Runs sc u (PortGrowth.record t) x y (559*physical u.n+115) ∧
      Primed t u R y s rr a d ds c k xs ∧ Trail x y u.n R k ∧
      PortGrowth.Archive x y u.n R k d c := by
  have bd : ∀i∈d.shelf.axes,i<physical u.n:=by rw [o.view.shelf];exact bound
  have sides:Shows (physical u.n) rr false d.shelf.rows d.shelf.cols:=by rw [o.view.shelf];exact shown
  obtain ⟨y,g,f,m⟩:=PortGrowth.recordRun (f:=⟨d,ds,Desk.pairRoster⟩)
    sc h.base.space h.base.stored h.base.arena h.base.buffer.live.factors.dim reg size loc wide
    h.base.encoded sides h.arm (o.dWords ps h.words) bd st (o.dFresh fr)
  have base:=h.base.move (f.protected size rfl wide)
  obtain ⟨lo,hi,high⟩:=PortRole.space h.base.arena wide
  have q:=(place R size).lower
  have same (j) (l:49≤j) (h:j<R+312*physical u.n):y.index j=x.index j:=
    f.bank size j (by unfold fixed;omega) (by omega)
  have low (j) (l:24≤j) (p:j≤29):y.index j=x.index j:=
    f.bank size j (by unfold fixed;omega) (by omega)
  refine ⟨y,g,⟨base,⟨h.arm.directory.copy ?_,?_,h.arm.root,
      (low _ (by decide) (by decide)).trans h.arm.leader,
      (low _ (by decide) (by decide)).trans h.arm.previous⟩,
     (low _ (by decide) (by decide)).trans h.parent,(low _ (by decide) (by decide)).trans h.gate,
     ?_,h.cargo.copy ?_,?_⟩,f,m⟩
  · intro i l r
    exact same _ (by unfold mark at l;omega) (by unfold PortArm.limit mark at r;omega)
  · intro i l
    exact (same _ (by unfold PortArm.owner mark;omega)
      (by unfold PortArm.owner mark;omega)).trans (h.arm.painted i l)
  · intro i l
    exact (same _ (by unfold PortArm.Donor.bank mark;omega)
      (by unfold PortArm.Donor.bank mark;omega)).trans (h.tags i l)
  · intro i l r
    exact same _ (by unfold PortArm.Donor.head mark at l;omega)
      (by unfold PortArm.Donor.last mark at r;omega)
  intro i l
  have ran:i<physical u.n:=by
    rcases PortRole.entered l with e|e|old
    · omega
    · omega
    exact bound _ old
  exact (same _ (by unfold PortRole.bank;omega) (by unfold PortRole.bank;omega)).trans (h.words i l)

#print axioms Bundle.sprig
end PortEpoch.Physical.Recut
