import PortChartRecutVision
import PortChartRecutFountain
import PortChartRecutSpace
import PortRoleFold

/-! Compile the signed role recoding, using only plus-sender link equations.
The temporary lane does not intersect the donor tape at T+9N. -/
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

open PortSeat (Hooks Locked handle depot)
open PortGauge.Trim.Yard (vault)
open PortSwing (setupRun stripeRun nextBit plusRun)
open PortRole (Words Same bank)
open PortScrub (atStep atRun)
open PortChart.Replay (hop)
open PortArm (slot owner)
open PortClockShift (code)
open PortChart.Exit (Books)
variable {l m n e h S : Nat} {w:Books P} {routes:Nat→List Nat}



variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
open PortRole (CutSafe recut locateBothRun SetUp sweepRun clippedBound)
open PortArm (address addressRun room)

theorem Palette.copy (v:Palette a ms c x n R) (lo:49≤R) (high:R+312*physical n≤vault n R)
    (keep:∀i,bank n R+physical n≤i→y.index i=x.index i) :
    Palette a ms c y n R := by
  refine ⟨?_,v.ports⟩
  intro D key l tag
  obtain ⟨m,eq,h⟩:=v.rows _ key _ tag
  exact ⟨m,eq,h.keep (by unfold bank handle;omega) lo (fun i _ hi=>keep i hi)⟩

/-- A role stripe update leaves control registers 24, 25, 26, and 28 intact.
The address calculation alone borrows 27. -/
structure Brush (n R:Nat) (x y:Ctrl F P) : Prop extends PortRole.Safe n R x y where
  arg:∀i,24≤i→i≤28→i≠27→y.index i=x.index i

theorem Brush.trans (f:Brush n R x y) (g:Brush n R y z) : Brush n R x z :=
  ⟨⟨fun i l h=>(g.keep i l h).trans (f.keep i l h),g.val.trans f.val,
    g.field.trans f.field,g.res.trans f.res⟩,fun i l h e=>(g.arg i l h e).trans (f.arg i l h e)⟩

theorem safeBrush (q:CutSafe n R x y) : Brush n R x y :=
  ⟨q.toSafe,fun i l h _=>q.fork i l h⟩

theorem Brush.marked (f:Brush n R x y) (lo:49≤R) (arm:Marked (mark n R) (physical n) x d.s c) :
    Marked (mark n R) (physical n) y d.s c := by
  refine ⟨arm.directory.copy ?_,?_,arm.root,(f.arg _ (by decide) (by decide) (by decide)).trans arm.leader,
    (f.arg _ (by decide) (by decide) (by decide)).trans arm.previous⟩
  · intro i l h
    unfold PortArm.limit mark at h
    unfold mark at l
    exact f.keep _ (by omega) (by unfold bank;omega)
  intro i b
  unfold owner mark
  exact (f.keep _ (by omega) (by unfold bank;omega)).trans (arm.painted _ b)

theorem Bundle.recodeRun (o:Bundle a d ms ds b i j c) (sc:Scalars P)
    (v:Base t u R y s rr (k::xs)) (wide:128≤header t)
    (arm:Marked (mark u.n R) (physical u.n) y d.s c) (mouth:y.index 25=d.s.mouth c)
    (bd:∀i∈a.shelf.axes,i<physical u.n) (kh:2*k+1<physical u.n)
    (colors:Palette a ms c x u.n R) (old:Words u.n R x a)
    (write:Painted a u.n R x y (observed d ds c (physical u.n))) :
    ∃z,Runs sc u (recut t) y z (487*physical u.n+75) ∧ Brush u.n R y z ∧
      Words u.n R z (a.clip c (2*k) (2*k+1)) := by
  have dim:=v.buffer.live.factors.dim
  obtain ⟨m,setup,facts⟩:=locateBothRun sc v.space v.stored v.arena dim
  have l:=(PortRole.space v.arena wide).2.2
  have patch:Brush u.n R y m:=⟨⟨fun _ h _=>facts.keep _ (by omega),facts.val,
    facts.field,facts.res⟩,fun _ _ _ _=>facts.keep _ (by omega)⟩
  have arms:=patch.marked (by omega) arm
  have prep:SetUp (mark u.n R) (bank u.n R) (physical u.n) m:=by
    refine ⟨by unfold mark;omega,by unfold mark bank;omega,facts.tag,facts.role,
      (facts.keep _ (by decide)).trans dim,?_⟩
    intro i b
    rw [arms.directory.slots.addr _ b]
    have lt:=arms.directory.slots.bounded _ b
    unfold owner mark bank
    constructor <;> omega
  obtain ⟨z,run,after⟩:=sweepRun sc u prep
  have copied:Painted a u.n R x m (observed d ds c (physical u.n)):=by
    intro i here
    exact (facts.keep _ (by unfold bank;omega)).trans (write _ here)
  refine ⟨z,(setup.seq run).mono (by omega),safeBrush (facts.safe l after),?_⟩
  intro label h
  have bound:=clippedBound bd kh label h
  exact (after.written label bound).trans (o.computed colors bd old copied arms (by unfold mark;omega)
    ((facts.keep _ (by decide)).trans mouth) facts.tip facts.bud h bound)

#print axioms Palette.copy
#print axioms Brush.trans
#print axioms safeBrush
#print axioms Brush.marked
#print axioms Bundle.recodeRun
end PortEpoch.Physical.Recut
