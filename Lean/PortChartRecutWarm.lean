import PortChartRecutRoutine
import PortChartGaugeRiseFees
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

open PortGauge.Trim.Yard.Files (Home mirror)
open PortGauge.Trim.Yard.Files.Repair (Mirror charged)
open PortChart.Exit.Reopen (bud)
variable {param past:Nat→Nat}

theorem Rated.over (f:Rated t u R x y) (a:Arena t u R x)
    (high:R+312*physical u.n≤vault u.n R) (i:Nat) (lo:vault u.n R≤i) :
    y.index i=x.index i :=
  f.high a i (by unfold bank;omega)

theorem Rated.home (f:Rated t u R x y) (a:Arena t u R x)
    (high:R+312*physical u.n≤vault u.n R)
    (h:Home x u.n R (vault u.n R) w param past) :
    Home y u.n R (vault u.n R) w param past := by
  refine charged h ⟨rfl,fun _ _=>⟨rfl,rfl⟩⟩ (fun i p _=>f.over a high i p) ?_
  intro l m
  rw [PortGauge.Deck.value,f.val]
  exact (h.data l m).fee

theorem Rated.mirror (f:Rated t u R x y) (a:Arena t u R x)
    (high:R+312*physical u.n≤vault u.n R)
    (h:Mirror x (physical u.n) S (vault u.n R) ds) :
    Mirror y (physical u.n) S (vault u.n R) ds := by
  apply h.move
  intro i l _
  exact f.over a high _ (by unfold PortGauge.Trim.Yard.Files.mirror at l;omega)

theorem Rated.locked (f:Rated t u R x y) (a:Arena t u R x)
    (high:R+312*physical u.n≤vault u.n R)
    (buds:∀k∈w.cs,bud w k<physical u.n) (h:Locked x u.n R w routes) :
    Locked y u.n R w routes :=
  h.transfer buds (fun _ p _=>f.over a high _ (by unfold handle at p;omega))
    (fun _ p _=>f.over a high _ (by unfold depot at p;omega))

theorem Rated.warm (f:Rated t u R x y) (a:Arena t u R x)
    (high:R+312*physical u.n≤vault u.n R)
    (r:Registry x (physical u.n) R (vault u.n R) cur)
    (h:Home x u.n R (vault u.n R) w param past)
    (m:Mirror x (physical u.n) S (vault u.n R) ds)
    (buds:∀k∈w.cs,bud w k<physical u.n)
    (k:Locked x u.n R w routes) (l:Locator x u.n R) :
    Registry y (physical u.n) R (vault u.n R) cur ∧
    Home y u.n R (vault u.n R) w param past ∧
    Mirror y (physical u.n) S (vault u.n R) ds ∧
    Locked y u.n R w routes ∧ Locator y u.n R :=
  ⟨f.reg a r,f.home a high h,f.mirror a high m,f.locked a high buds k,f.loc a high l⟩

#print axioms Rated.over
#print axioms Rated.home
#print axioms Rated.mirror
#print axioms Rated.locked
#print axioms Rated.warm
end PortEpoch.Physical.Recut
