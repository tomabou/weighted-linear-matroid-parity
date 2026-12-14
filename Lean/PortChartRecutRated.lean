import PortChartRecutRecode
import PortChartRecutSupply

/-! The signed-role exception is a separate lane from T+12N. No write in
this phase can reach the archive, owner remap, cap, or diary files. -/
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

open PortArm.Donor (Stage)
open PortArm (Window)
open PortClip (Safe safeOpening)
open PortScanArena (location)

structure Rated (t:Table) (u:Input F P) (R:Nat) (x y:Ctrl F P) : Prop where
  protected₀:Protected t u R x y
  fixed:∀i,top t u≤i→(i<mark u.n R ∨ mark u.n R+12*physical u.n≤i)→
    i<bank u.n R ∨ bank u.n R+physical u.n≤i→y.index i=x.index i
  val:y.value=x.value
  field:y.field=x.field

theorem Rated.trans (f:Rated t u R x y) (g:Rated t u R y z) : Rated t u R x z :=
  ⟨f.protected₀.trans g.protected₀,fun _ l h k=>(g.fixed _ l h k).trans (f.fixed _ l h k),
    g.val.trans f.val,g.field.trans f.field⟩

theorem Rated.high (f:Rated t u R x y) (ar:Arena t u R x)
    (i:Nat) (hi:bank u.n R+physical u.n≤i) : y.index i=x.index i := by
  have:=ar.above
  unfold bank at hi
  exact f.fixed _ (by omega) (by unfold mark;omega) (by unfold bank;omega)

theorem Rated.opened (t:Table) (f:PortClip.Safe u R x y) : Rated t u R x y := by
  have :=PortFreshBank.before t u
  refine ⟨safeOpening t f,?_,f.val,f.field⟩
  intro i lo out _
  unfold top at lo
  exact f.same _ (by omega) (by omega)

theorem Rated.stage (p:Stage t u R x y) (hn:0<physical u.n) : Rated t u R x y := by
  have :=PortFreshBank.before t u
  refine ⟨p.protected hn,?_,p.val,p.field⟩
  intro i lo out _
  unfold top at lo
  exact p.keep _ (by omega) (by unfold PortArm.Donor.bank PortArm.Donor.last;omega)

theorem Rated.roles (f:Brush u.n R x y) (wide:128≤header t) : Rated t u R x y := by
  have :=PortFreshBank.before t u
  refine ⟨f.protect wide,?_,f.val,f.field⟩
  intro i lo _ out
  unfold top at lo
  exact f.keep _ (by omega) out

theorem Rated.apply (f:Window t u R x y) : Rated t u R x y := by
  have :=PortFreshBank.before t u
  have endQ : positions t u=queueBase t u+2*physical u.n := rfl
  refine ⟨f.protected,?_,f.val,f.field⟩
  intro i lo out _
  unfold top at lo
  exact f.keep _ (by omega) (by omega) (by unfold PortArm.limit;omega)

theorem Rated.pre (f:Rated t u R x y) (ar:Arena t u R x) : Prefix t u x y :=
  Prefix.mask (f.protected₀.mask ar) f.val

theorem Rated.colors (f:Rated t u R x y) (ar:Arena t u R x)
    (high:R+312*physical u.n≤vault u.n R) (p:Palette a ms c x u.n R) :
    Palette a ms c y u.n R := p.copy (Nat.le_of_lt (PortArm.room ar).2.1) high (f.high ar)

#print axioms Rated.trans
#print axioms Rated.high
#print axioms Rated.opened
#print axioms Rated.stage
#print axioms Rated.roles
#print axioms Rated.apply
#print axioms Rated.pre
#print axioms Rated.colors
end PortEpoch.Physical.Recut
