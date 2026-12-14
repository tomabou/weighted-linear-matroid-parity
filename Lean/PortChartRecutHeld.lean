import PortChartRecutHeat
import PortOwnerPromoted
import PortEpochResources
import PortFreshControlBound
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


structure Held (t:Table) (u:Input F P) (R r p:Nat) (stock:List Nat)
    (rr:Roster) (s:Store F) (x:Ctrl F P) (w:Books P) (num past:Nat→Nat)
    (routes:Nat→List Nat) (f:Frontline F P) (d:Desk F P) (ds:Nat→Option Nat) : Prop where
  ready:PortGauge.Trim.Yard.Files.Repair.Ready t u R x s rr w d ds num past
  stem:x.index 32=r
  exit:x.index 35=p
  flag:x.index 36≠0 ↔ Log.mustFold f.desk p r=true
  stored:Stored t u x stock
  loc:Locator x u.n R
  locked:Locked x u.n R w routes
  cached:Cached x (physical u.n) R (vault u.n R) w
  view:AwakeView f.desk d f.mark ds
  deep:PortDeep.Exact u.n R x f.desk w
  signed:Signed u.n R x d w
  cold:Available t u R x w
  empty:x.result=[]
  slotted:Slotted u.n w num
  strips:PortStrips.Board t u R d x

theorem Thermal.ready (h:Thermal x y) (wide:128≤header t)
    (a:PortGauge.Trim.Yard.Files.Repair.Ready t u R x s rr w d ds num past) :
    PortGauge.Trim.Yard.Files.Repair.Ready t u R y s rr w d ds num past := by
  have r:=(PortRole.space a.plan.arena wide).2.2
  have gap:=a.bank.space.upper
  have pos:=a.bank.space.nonzero
  have plan:Plan t u R y rr d:=by
    have :=PortRoster.bounds t u
    refine a.plan.relocated (fun i e=>h.keep _ (by omega)) ?_
    intro i mi
    rw [←a.plan.prices _ mi]
    unfold key
    rw [h.val _ (by unfold ptr;omega),h.val _ (by unfold ptr;omega)]
  have tags:Tagged (mark u.n R) (physical u.n) y ds:=
    fun i hi=>(h.unchanged _ (by unfold PortArm.Donor.bank mark;omega)).trans (a.tags i hi)
  refine a.updated (fun i e=>h.unchanged _ (by unfold PortStrips.InPark at e;omega))
    plan (h.live a.live) tags ⟨rfl,fun _ _=>⟨rfl,rfl⟩⟩ ?_
  intro i mi
  obtain ⟨l,m,_⟩:=a.bank.interval mi
  have saved:=a.bank.data i mi
  rw [←saved.fee,PortGauge.Deck.value,PortGauge.Deck.value,
    h.val _ (by omega),h.val _ (by omega)]

theorem Thermal.banks (h:Thermal x y)
    {L:Labels} (old:PortBatchArchive.Banks t u bid L x) :
    PortBatchArchive.Banks t u bid L y := by
  have lo:=PortScanArena.below t u
  have p:=PortScanArena.order t u
  have base:=PortFreshBank.before t u
  have end₀ : extent t u=positions t u+ParityPriceDigits.count u := rfl
  have end₁ : queueBase t u=flags t u.n+ParityPriceDigits.count u := rfl
  refine ⟨old.tracked.move ?_ ?_,old.manifest.move ?_,?_⟩
  · intro i hi;exact h.unchanged _ (by omega)
  · intro i hi;exact h.unchanged _ (by omega)
  · intro i lo hi;exact h.unchanged _ (by omega)
  rw [h.unchanged _ (by omega)];exact old.room

theorem Thermal.cold (h:Thermal x y) (low:128≤R)
    (old:Available t u R x w) : Available t u R y w :=
  ⟨old.toDense.move (fun i l _=>h.unchanged i (by unfold stripe vault at l;omega)),
    (h.unchanged _ (by have:=PortGauge.Reroll.controlFloor t u.n;omega)).trans old.pointer⟩

theorem heated (sc:Scalars P)
    (v:Promoted t u R S r γ p k legs xs rr s x w num past routes f.desk d f.mark ds)
    (app:Turnstile sc u f (forgetKey w k))
    (tree:Fork app.corner.family r p (conduit r legs))
    (mat:Match f.desk s)
    (buds:∀l∈(forgetKey w k).cs,bud (forgetKey w k) l<physical u.n)
    (cold:Available t u R x (forgetKey w k))
    (empty:x.result=[]) (sl:Slotted u.n (forgetKey w k) num)
    (board:PortStrips.Board t u R d x) (wide:128≤header t) :
    ∃y,Runs sc u (heat t) x y (heatFee t u.n) ∧ Thermal x y ∧
      Held t u R r p xs rr s y (forgetKey w k) num past routes f d ds := by
  have plan:=v.ready.plan
  have low:=(PortRole.space plan.arena wide).2.2
  have high:=v.ready.bank.space.upper
  have pos:=v.ready.bank.space.nonzero
  have price:Prices t u x f.desk:=by
    unfold Prices
    rw [←v.view.shelf,←v.view.height]
    exact plan.prices
  have bound:∀i∈f.desk.shelf.axes,i<physical u.n:=by rw [←v.view.shelf];exact plan.bound
  have shown:Shows (physical u.n) rr false f.desk.shelf.rows f.desk.shelf.cols:=
    by rw [←v.view.shelf];exact plan.sides
  have lr:=app.corner.live (finish tree.left)
  have lp:=app.corner.live (finish tree.right)
  obtain ⟨y,run,h,flag⟩:=heatRun sc v.ready.live plan.space.toLayout plan.encoded
    shown price app.corner.sparse mat lr lp (bound _ lr) (bound _ lp) v.post.stem v.post.mate
  have header₀:=PortFreshBank.before t u
  refine ⟨y,run,h,h.ready wide v.ready,(h.keep 32 (by decide)).trans v.post.stem,
    (h.keep 35 (by decide)).trans v.post.mate,flag,?_,?_,?_,?_,v.view,?_,?_,h.cold low cold,
    h.res.trans empty,sl,?_⟩
  · exact v.stored.keep (fun i l _=>h.unchanged i (by omega))
  · exact v.loc.transport (fun i l _=>h.unchanged i (by unfold table at l;omega))
  · exact v.locked.transfer buds (fun i l _=>h.unchanged i (by unfold handle at l;omega))
      (fun i l _=>h.unchanged i (by unfold depot at l;omega))
  · apply v.cached.keep (by omega) v.ready.bank.link
    rintro i (rfl|rfl|⟨l,_⟩)
    · exact h.unchanged _ (by unfold PortOwnerView.index;omega)
    · exact h.unchanged _ (by unfold PortOwnerView.index;omega)
    exact h.unchanged _ (by omega)
  · intro i mi
    rw [←v.deep i mi]
    unfold key
    rw [h.val _ (by unfold ptr PortDeep.base;omega),h.val _ (by unfold ptr PortDeep.base;omega)]
  · intro i mi
    rw [←v.signed i mi]
    unfold key
    rw [h.val _ (by unfold ptr PortShadow.base;omega),h.val _ (by unfold ptr PortShadow.base;omega)]
  exact board.copy fun i l _=>h.unchanged i (by unfold PortStrips.base at l;omega)

#print axioms Thermal.ready
#print axioms Thermal.banks
#print axioms Thermal.cold
#print axioms heated
end PortEpoch.Physical.Recut
