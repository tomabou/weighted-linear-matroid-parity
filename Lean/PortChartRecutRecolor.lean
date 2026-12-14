import PortChartRecutRecode
/-! Signed activation stripe followed by recoding. Cost is affine in
the number of actual archived marks, each repeated pass is charged to
exactly the same donor as the physical retirement sequence. -/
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


def recolor (t:Table) := (address t ;;ₚ fountain) ;;ₚ recut t

def recolorFee (n k:Nat) := 424*physical n+66+fountainFee n k+(487*physical n+75)

theorem Bundle.recolorRun (o:Bundle a d ms ds b i j c) (sc:Scalars P)
    (v:Base t u R x s rr (k::xs)) (wide:128≤header t)
    (arm:Marked (mark u.n R) (physical u.n) x d.s c) (mouth:x.index 25=d.s.mouth c)
    (bd:∀i∈a.shelf.axes,i<physical u.n) (kh:2*k+1<physical u.n)
    (colors:Palette a ms c x u.n R) (old:Words u.n R x a)
    (reg:x.index (R+298*physical u.n)=vault u.n R)
    (high:R+312*physical u.n≤vault u.n R)
    (stream:Parcel (mark u.n R) (physical u.n) (observed d ds c (physical u.n)) x) :
    ∃z,Runs sc u (recolor t) x z (recolorFee u.n (observed d ds c (physical u.n)).length) ∧
      Brush u.n R x z ∧ Words u.n R z (a.clip c (2*k) (2*k+1)) := by
  obtain ⟨m,e,q,facts⟩:=addressRun sc v.space v.arena v.buffer.live.factors.dim
  have g:Brush u.n R x m:=⟨⟨fun _ l _=>q.keep _ (by omega),q.val,q.field,q.res⟩,
    fun _ _ _ _=>q.keep _ (by omega)⟩
  have lo:=(PortArm.room v.arena).2.1
  have ptr:=facts.ptr
  simp only [slot,Nat.mul_zero,Nat.add_zero] at ptr
  have observedM:Parcel (mark u.n R) (physical u.n) (observed d ds c (physical u.n)) m:=
    stream.copy (fun _ h _=>q.keep _ (by unfold PortArm.Donor.head mark at h;omega))
  have arms:=g.marked (by omega) arm
  have cols:Palette a ms c m u.n R:=colors.copy (by omega) high
    (fun _ h=>q.keep _ (by unfold bank at h;omega))
  have pos:=Nat.lt_of_lt_of_le v.buffer.live.positive v.buffer.live.narrow
  obtain ⟨y,e',h,write⟩:=fountainRun sc u (by omega) pos facts.dim ptr
    ((q.keep _ (by omega)).trans reg) high bd (synced o.view arms.directory bd)
    (o.signals cols bd) observedM
  have gy:=g.trans (safeBrush h)
  have vy:=v.move (gy.protect wide)
  have before:Words u.n R m a:=by
    intro l h
    exact (q.keep _ (by unfold bank;omega)).trans (old _ h)
  obtain ⟨z,e₃,tint,words⟩:=o.recodeRun sc vy wide (gy.marked (by omega) arm)
    ((gy.arg _ (by decide) (by decide) (by decide)).trans mouth) bd kh cols before write
  exact ⟨z,(e.seq e').seq e₃,gy.trans tint,words⟩

#print axioms Bundle.recolorRun
end PortEpoch.Physical.Recut
