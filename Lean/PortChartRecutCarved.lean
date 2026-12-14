import PortChartRecutFit
import PortDeepRecut
import PortRefreshFold

/-! Exact exceptions of the rank phase after the birth record has been
written. They cover the two fresh scalar fields at each of three mirrors.
Queue indices may also change as the physical mask is rematerialized. -/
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

open PortDeep (Sprouted sprout)
open PortShadow (Signed)
open PortRefresh (Prices Freshened installPrices Plan)
open PortLaunch.Records (ptr)
open PortOwnerView (reshape)
open PortScanArena (location)

theorem Primed.matrixRun (v:Primed t u R x s rr a d ds c k xs) (sc:Scalars P) :
    ∃y,Runs sc u (PortArm.apply t) x y (PortArm.cost (physical u.n)) ∧
      PortArm.Window t u R x y ∧ Fitted t u R y s rr a d ds c k xs := by
  have ar:=v.base.arena
  obtain ⟨z,g,f,marks,dir⟩:=PortArm.applyRun sc v.base.space v.base.stored ar
    v.base.buffer.live.factors.dim v.arm
  have high := (PortArm.room ar).2.2.1
  have qbase : positions t u=queueBase t u+2*physical u.n := rfl
  have lo := (PortArm.room ar).2.1
  have loc := PortScanArena.location u.n R
  have free (j : Nat) (p : PortArm.Donor.bank (mark u.n R) (physical u.n)≤j) :
      z.index j=x.index j := by
    unfold PortArm.Donor.bank at p
    exact f.keep j (by omega) (by omega) (by unfold PortArm.limit;omega)
  refine ⟨z,g,f,v.base.move f.protected,
    (f.arg ar _ (by decide) (by decide)).trans v.parent,
    (f.arg ar _ (by decide) (by decide)).trans v.gate,
    marks,⟨dir,?_,v.cargo.copy (fun j l _=>free _ (by
      unfold PortArm.Donor.bank;unfold PortArm.Donor.head at l;omega))⟩,?_⟩
  · exact fun j hj=>(free _ (Nat.le_add_right _ _)).trans (v.tags j hj)
  intro i mi
  exact (free _ (by unfold PortArm.Donor.bank mark bank;omega)).trans (v.words _ mi)


def outsideValues (u:Input F P) (t:Table) (R k i:Nat) :=
  (i<ptr (queueBase t u) (2*k) ∨ ptr (queueBase t u) (2*k)+4≤i) ∧
  (i<ptr (PortShadow.base u.n R) (2*k) ∨ ptr (PortShadow.base u.n R) (2*k)+4≤i) ∧
  (i<ptr (PortDeep.base (vault u.n R) (physical u.n)) (2*k) ∨
    ptr (PortDeep.base (vault u.n R) (physical u.n)) (2*k)+4≤i)

structure Carved (t:Table) (u:Input F P) (R:Nat) (x y:Ctrl F P) (k:Nat) : Prop where
  base:x.index (header t+1)≤y.index (header t+1)
  fixed:∀i,top t u≤i→i<x.index (header t+1)→
    i<mark u.n R ∨ mark u.n R+12*physical u.n≤i→y.index i=x.index i
  res:y.result=x.result
  values:∀i,outsideValues u t R k i→y.value i=x.value i
  small:2*k+1<physical u.n

theorem Carved.qvals (p:Carved t u R x y k) (v:Arena t u R x) (ln:0<u.n) :
    ∀i,vault u.n R≤i→i<vault u.n R+8*physical u.n→y.value i=x.value i := by
  intro l lo hi
  have :=PortDeep.over ln R
  have :=(PortArm.room v).2.2.1
  have e:positions t u=queueBase t u+2*physical u.n:=rfl
  have :=p.small
  apply p.values
  unfold outsideValues ptr PortShadow.base PortDeep.base
  omega

theorem Carved.close (f:Carved t u R x y k) (g:Guard t u y z)
    (val:z.value=y.value) (res:z.result=y.result) : Carved t u R x z k :=
  ⟨Nat.le_trans f.base g.baseOk,fun i l e h=>
    (g.fixed _ l (Nat.lt_of_lt_of_le e f.base)).trans (f.fixed i l e h),res.trans f.res,
    fun i live=>(congrFun val i).trans (f.values i live),f.small⟩

theorem Carved.window (f:PortArm.Window t u R x y) (a:Arena t u R x)
    (small:2*k+1<physical u.n) : Carved t u R x y k := by
  have :=PortFreshBank.before t u
  have endQ:positions t u=queueBase t u+2*physical u.n:=rfl
  refine ⟨Nat.le_of_eq (f.protected.strong a.above).1.symm,?_,f.res,fun i _=>congrFun f.val i,small⟩
  intro i lo _ out
  unfold top at lo
  exact f.keep _ (by omega) (by omega) (by unfold PortArm.limit;omega)

theorem Carved.next (f:Carved t u R x y k)
    (idx:∀i,i<10 ∨ 23<i→z.index i=y.index i) (val:∀i,outsideValues u t R k i→z.value i=y.value i)
    (res:z.result=y.result) : Carved t u R x z k := by
  have :=PortFreshBank.before t u
  refine ⟨Nat.le_trans f.base (Nat.le_of_eq (idx _ (by omega)).symm),?_,res.trans f.res,
    fun i live=>(val i live).trans (f.values i live),f.small⟩
  intro i lo hi out
  unfold top at lo
  exact (idx i (by omega)).trans (f.fixed i lo hi out)

#print axioms Primed.matrixRun
#print axioms Carved.qvals
#print axioms Carved.close
#print axioms Carved.window
#print axioms Carved.next
end PortEpoch.Physical.Recut
