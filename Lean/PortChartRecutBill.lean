import PortChartRecutRoutine
import BoardChronicleRecutTariff
import PortEpochSelectRoute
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

open PortChart.Exit.Sweeper (Match)
open PortChart.Exit.Sweeper.Evict (Stable Trace paired)
open PortClipVacant (Zero)
open PortOwnership (Owned)
open PortEpoch.Physical.Door (Stamp)
open PortChart.Exit (latch Turnstile)
variable {f:Frontline F P} {U:Units f.desk.s.g Nat} {V:PortPrefix.Book F P}

open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortGauge.Trim.Yard.Files (rootCell)
open PortSeat (Locator table)
open PortGrowth (Trail fixed place)
variable {cur:Nat}

open PortBill (cost)
open PortPrefix (spent diff)
open PortArmPay (minimum)
open PortEpoch.Later.Selection (margin)
open PortResidual (tariff)
open PortDispatchSteps (total)
open PhaseMachine (Bill)
open FiveStoreBudget (credit adds)
variable {fuel deg lag extra unit:Nat} {W:PortPrefix.Book F P}


/-- Any linear supplement may be reserved for the caller, in addition to
    the exact ordered branch selection, pop and post-append commands. -/
def toll (A:Recipe .rect (2*K) (4*K+1)) (unit:Nat) :=
  minimum A + margin A.tab + unit + 10000

def pathFee (A:Recipe .rect (2*K) (4*K+1)) (n m r q lag extra:Nat) :=
  (lag+(220*physical n+67))+routineFee A n m r q+(554*physical n+121)+extra+1

theorem paidPath (A:Recipe .rect (2*K) (4*K+1)) (B:Bill)
    (hn:0<n) (cap:toll A unit≤total A fuel) (deg:Nat)
    (pre:lag≤(margin A.tab+500)*(physical n*width n))
    (post:extra≤unit*(physical n*width n))
    (parts:B.factors=1+2*m ∧ B.rebuilds=r+q) :
    pathFee A n m r q lag extra ≤ cost B (tariff A fuel deg n) := by
  let c:=total A fuel
  let N:=physical n
  let H:=physical n*width n
  let L:=(physical n)^2+StencilRepeat.fee A (physical n)
  have rank:=PortArmPay.fixed A hn (Nat.le_refl _) r
  have ops:=PortArmPay.variablePay A (Nat.le_refl _) n m q
  have charge:=indexed n m hn
  have lim:=(show minimum A+margin A.tab+unit+10000≤c from cap)
  have ine:=Nat.mul_le_mul_right (H+r*L) lim
  have inc:=Nat.mul_le_mul_right (2*m*H+q*L)
      (show minimum A+1300≤c by omega)
  have low:64≤N:=by unfold N physical;omega
  have lift₀:N≤H:=Nat.le_mul_of_pos_right _ (FiveBound.width_pos hn)
  change lag≤(margin A.tab+500)*H at pre
  change extra≤unit*H at post
  change _≤1300*(H+2*m*H) at charge
  change _≤minimum A*(H+r*L) at rank
  change _≤minimum A*(2*m*H+q*L) at ops
  refine Nat.le_trans ?_ (PortArmPay.costPart parts n (StencilRepeat.fee A N) c deg)
  change _≤c*(H+r*L)+c*(2*m*H+q*L)
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_add (margin A.tab),
    Nat.mul_add unit,Nat.mul_add 10000] at ine
  rw [Nat.add_mul,Nat.mul_add 1300] at inc
  rw [Nat.mul_add 1300] at charge
  rw [Nat.add_mul] at pre
  unfold pathFee routineFee primeFee recolorFee pressFee budget pigmentFee fountainFee rowCost
    PortClip.openFee PortArm.Donor.allowance PortArm.cost PortArm.Donor.fee
  unfold PortEpoch.Physical.Recut.extra at charge
  unfold N at low lift₀
  omega

theorem noteCounts (V:PortPrefix.Book F P)
    (stem:a.s.before c=some i) (n:Nat) (ds:Nat→Option Nat) (s:Store F)
    (d:Desk F P) (k r q:Nat) :
    let W:=note V n s a d ds c k r q
    (diff (spent n W) (spent n V)).factors=1+2*(observed d ds c (physical n)).length ∧
    (diff (spent n W) (spent n V)).rebuilds=r+q := by
  have one:credit (operation s a d c k i)=1:=rfl
  dsimp only
  unfold note stage
  rw [stem]
  exact PortArmPay.due (Or.inl rfl) one

theorem Printed.funded
    (_out:Printed t u R f d ds w c k x y s s₁ s₂ rr xs r q V)
    (A:Recipe .rect (2*K) (4*K+1)) (hn:0<u.n)
    (stem:f.desk.s.before c=some i)
    (cap:toll A unit≤total A fuel) (deg:Nat)
    (pre:lag≤(margin A.tab+500)*(physical u.n*width u.n))
    (post:extra≤unit*(physical u.n*width u.n))
    (edits:W.log.edits=(note V u.n s f.desk d ds c k r q).log.edits)
    (resets:W.resets=(note V u.n s f.desk d ds c k r q).resets) :
    pathFee A u.n (observed d ds c (physical u.n)).length r q lag extra ≤
      cost (diff (spent u.n W) (spent u.n V)) (tariff A fuel deg u.n) := by
  have counts:=noteCounts V stem u.n ds s d k r q
  refine paidPath A _ hn cap deg pre post ?_
  change adds W.log.edits-adds V.log.edits=_ ∧ W.resets-V.resets=_
  rw [edits,resets]
  exact counts

#print axioms paidPath
#print axioms noteCounts
#print axioms Printed.funded
end PortEpoch.Physical.Recut
