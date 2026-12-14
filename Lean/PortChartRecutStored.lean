import PortChartRecutResident
import PortChartRecutStash
import PortEpochBirthFlags
import PortDoorAppend
import BoardLatch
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

theorem Stationed.stashRun (sc:Scalars P)
    (a:Stationed t u R V s x (k::xs) bid f w routes rr num past d ds)
    (wide:128≤header t) (stem:x.index 32=r) (exit:x.index 35=p)
    (buds:∀l∈w.cs,bud w l<physical u.n) :
    ∃y,Runs sc u (stash t) x y (220*physical u.n+67) ∧
      Stationed t u R V s y (k::xs) bid f w routes rr num past d ds ∧
      y.index 32=r ∧ y.index 35=p ∧ y.index (scratch u.n R)=2*k:=by
  have low:=(PortRole.space a.ready.plan.arena wide).2.2
  have pos:=a.strips.pos
  obtain ⟨y,run,g,prior,h,reg⟩:=stashFresh sc a.ready.plan wide a.stored
  have j:Drift t u R x y:=drift wide low g
  have below:=PortFreshBank.controlBound t u a.ready.plan.space.legal.2
  have cr:=PortFreshBank.controlWide t u.n wide
  have start₀:=PortFreshBank.before t u
  have high:=a.ready.bank.space.upper
  have nn:=a.ready.bank.space.nonzero
  have area:=a.area
  have supply:Stored t u y (k::xs):=a.stored.keep (fun i l u₀=>
    g.keep _ (by omega) (.inl (by unfold PortStrips.base;omega)))
  have vacant:Available t u R y w:=
    ⟨a.cold.toDense.move (fun i l _=>g.keep _ (by unfold stripe at l;omega)
      (.inr (by unfold PortStrips.stop;unfold stripe at l;omega))),
    (g.keep _ (by omega) (.inl (by unfold PortStrips.base;omega))).trans a.cold.pointer⟩
  exact ⟨_,run,⟨j.file wide a.ready,supply,j.loc pos a.loc,j.locked pos buds a.locked,
    j.cache pos a.ready.bank.link a.cached,a.view,j.deep a.deep,j.signed a.ready.plan a.signed,
    vacant,g.res.trans a.empty,a.slotted,a.strips.copy prior,j.flags a.ready.plan.arena a.flags,
    a.stamp,area⟩,(h _ (by decide) (by decide)).trans stem,
    (h _ (by decide) (by decide)).trans exit,reg k xs rfl⟩

theorem Stationed.inspectInputs
    (a:Stationed t u R V s x (k::xs) bid f w routes rr num past d ds)
    (app:Turnstile sc u f w) (tree:Fork app.corner.family r p (conduit r legs))
    (mir:Mirror f w routes) (lib:Library u f w routes storage)
    (small:2*k+1<physical u.n) (nd:(k::xs).Nodup)
    (fr:f.desk.shelf.Fresh (f.desk.tag (conduit r legs) (2*k) (2*k+1))) :
    Bundle f.desk d f.mark ds app.corner.family r p (conduit r legs) ∧
      Inputs t u R f d ds w (conduit r legs) k x s rr xs w.cs.length V := by
  have o:Bundle f.desk d f.mark ds app.corner.family r p (conduit r legs):=
    ⟨a.view,tree,rfl,fun on=>app.corner.live on⟩
  have signed:Signed u.n R x f.desk w:=fun i mi=>
    a.signed i (by rw [a.view.shelf];exact mi)
  have stem:f.desk.s.before (conduit r legs)=some r:=by simp [Book.before,conduit,Cutout.parent]
  exact ⟨o,o.inputs app rfl mir lib a.ready.plan a.ready.live a.stored a.ready.tags
    a.ready.reg a.loc a.locked.content signed a.deep a.stamp small nd stem fr⟩

theorem Stationed.mountRun (sc:Scalars P)
    (a:Stationed t u R V s x (k::xs) bid f w routes rr num past d ds)
    (step:Bundle f.desk d f.mark ds U i j c)
    (inp:Inputs t u R f d ds w c k x s rr xs w.cs.length V)
    (wide:128≤header t) (saved:x.index (scratch u.n R)=2*k)
    (out:Printed t u R f d ds w c k x y s s₁ s₂ rr xs r q V)
    (app:Appended t u R y z s₂ rr f d ds w c k routes num past) :
    ∃ v,Runs sc u (mount t) z v (554*physical u.n+121) ∧ Drift t u R z v ∧
      PortStrips.Board t u R (aliasAfter f.desk d c k) v:=by
  have pos:=a.strips.pos
  have large:64≤physical u.n:=by unfold physical;omega
  have reg:=a.ready.plan.arena
  have old:=a.strips.copy (y:=z) (fun i lo hi=>
    (app.strips _ lo (by unfold PortStrips.output at hi;omega)).trans
      (out.strips reg _ lo (by unfold PortStrips.output at hi;omega)))
  have stow:z.index (scratch u.n R)=2*k:=
    (app.strips _ (by unfold scratch;omega) (by unfold scratch;omega)).trans
      ((out.stash reg).trans saved)
  obtain ⟨v,run,m,board⟩:=PortStrips.mountRun sc wide old app.ready.plan (laneFact step inp) stow
  exact ⟨v,run,drift wide (PortRole.space reg wide).2.2 m,board⟩

#print axioms Stationed.stashRun
#print axioms Stationed.inspectInputs
#print axioms Stationed.mountRun
end PortEpoch.Physical.Recut
