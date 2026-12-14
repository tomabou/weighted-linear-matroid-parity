import PortChartRecutStored
import BoardChronicleCapLedger
import BoardChronicleCapTariff
import BoardChronicleCapRange
namespace PortEpoch.Physical.Recut
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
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

open PortRoster (Layout Slot)
open PortChart.Replay (Untouched)
open PortEpoch.Physical.Schur (inspect inspectRun inspectFee target Readback)
open PortChart.Exit.Sweeper (Realized)
open BoardCalendar (Log conduit)
open BoardWalk (Legs)

open PortGauge.Trim.Yard.Files.Repair (Ready)
open PortGauge.Trim.Yard.Files.Repair.Rise (Slotted)
open PortOwnerView (Cached)
open PortOwnerView.Arm (Promoted)
open PortEpoch.Physical.Reader.Clean (Available stripe)
open PortGauge.Reroll (control controlEq)
open PortChart.Exit.Station (forgetKey)
open PortChart.Exit.Reopen (bud)
open PortChart.Exit.SignedSweep (Flags)
open PortDeadlineMerge (key)
open PortPivot (Bid)
variable {num past:Nat→Nat} {legs:Legs} {γ:Nat} {bid:Bid}



open PortOwnerView (Paired)
open PortEpoch.Later.Selection (Drift drift)
open PortStrips.Recede (collapse collapseFee shrinkRun Changed)


open PortChart.Exit (Mirror Library)
open PortChart.Exit.RoundState.Rotor (Sheet)
open PortEpoch.Later (Awake)
variable {X:Sheet F P} {storage:Nat→Nat→List Nat}


open PortChart.Exit.Reopen (Shell)
open PortChart.Exit.Reopen.Gauge.Stack (extend)
open PortEpoch.Later.Selection (freshCells banners laneFact)
open PortStrips (stash scratch stashFresh mount mountRun)
variable {o v:Ctrl F P}

open PortChart.Exit (Mounted)

open PortPrefix (Extends diff spent)
open PortEpoch.Physical.Door (Supplement)
open PortEpoch.Later (remains)
open PortChart.Exit (Pocket Settlement)
open PortChart.Exit.Chronicle (reward)
open PortBill (cost rent)
open PortDispatchLedger (kernel)
variable {z₀:Log F P} {pool:Nat→ForestLine.Executable.Roster}
  {kids:List Nat} {Y:Pocket F P} {D E:PortLedger.Record}
  {V₀:PortPrefix.Book F P}

theorem Held.zero (a:Held t u R r p xs rr s x w num past routes f d ds)
    (wide:128≤header t) (flags:Flags t u bid f x)
    (buds:∀l∈w.cs,bud w l<physical u.n) :
    Held t u R r p xs rr s (setI x 10 0) w num past routes f d ds ∧
      Flags t u bid f (setI x 10 0):=by
  let y:=setI x 10 0
  have lo:=(PortRole.space a.ready.plan.arena wide).2.2
  have pos:=a.strips.pos
  have g:PortStrips.Fence u.n R x y:=
    ⟨fun i t _=>set_ne x _ (by omega),rfl,fun _ _=>rfl,rfl⟩
  have m:Drift t u R x y:=drift wide lo g
  have h:Thermal x y:=⟨fun i j=>set_ne x _ (by omega),fun _ _ _=>rfl,fun _ _=>rfl,rfl⟩
  have header₀:=PortFreshBank.before t u
  exact ⟨⟨m.file wide a.ready,a.stem,a.exit,a.flag,
    a.stored.keep (fun i l _=>h.unchanged _ (by omega)),m.loc pos a.loc,
    m.locked pos buds a.locked,m.cache pos a.ready.bank.link a.cached,a.view,
    m.deep a.deep,m.signed a.ready.plan a.signed,h.cold lo a.cold,a.empty,
    a.slotted,a.strips.copy (fun i l _=>h.unchanged _ (by unfold PortStrips.base at l;omega))⟩,
    h.banks flags⟩

local notation "front₀" => Frontline.mk z₀.desk ms pool

theorem afterFalse
    (actual:Y=Pocket.put z₀ ms pool w kids legs r p (2*k) (2*k+1) routes)
    (off:Log.mustFold z₀.desk p r=false) :
    Y.result.spent=false ∧ Y.result.front=front₀ ∧ Y.result.book=w ∧ Y.pages=routes:=by
  subst Y
  simp [Pocket.put,Settlement.done,off,Settlement.front]

theorem afterTrue
    (actual:Y=Pocket.put z₀ ms pool w kids legs r p (2*k) (2*k+1) routes)
    (on:Log.mustFold z₀.desk p r=true) :
    Y.result.spent=true ∧ Y.result.front=latch front₀ (conduit r legs) (2*k) (2*k+1) ∧
    Y.result.book=w.folder z₀.desk (conduit r legs) (2*k) (2*k+1) ∧
    Y.pages=extend z₀.desk w (conduit r legs) routes:=by
  subst Y
  simp [Pocket.put,Settlement.done,on,Settlement.front,latch]
  rfl

#print axioms Held.zero
#print axioms afterFalse
#print axioms afterTrue
end PortEpoch.Physical.Recut
