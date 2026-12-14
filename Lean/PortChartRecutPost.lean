import PortChartRecutStored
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

theorem Stationed.cells
    (a:Stationed t u R V s x (k::xs) bid f w routes rr num past d ds)
    (out:Printed t u R f d ds w c k x y s s₁ s₂ rr xs r q V)
    (app:Appended t u R y z s₂ rr f d ds w c k routes num past)
    (m:Drift t u R z v) :
    Available t u R v (w.folder f.desk c (2*k) (2*k+1)):=by
  have early:=PortFreshBank.controlBound t u a.ready.plan.space.legal.2
  have pos:=a.strips.pos
  have n:=out.small
  have old:=out.cold a.ready.plan.arena (by omega) a.area a.cold
  refine freshCells _ _ _ _ n ⟨old.toDense.move ?_,?_⟩
  · intro i lo hi
    have hiN:=Nat.mul_le_mul_left (physical u.n) (show 1≤physical u.n by omega)
    rw [Nat.mul_one] at hiN
    unfold stripe at lo hi
    exact (m.steady pos i (by omega)).1.trans (app.upper _ (by omega) (.inl (by omega)))
  have ar:=a.area
  have lo:128≤R:=m.low
  have high:96<control t u.n+17:=by
    have b:=PortGauge.Deck.span t u.n
    have e:64≤physical u.n:=by unfold physical;omega
    unfold PortGauge.Reroll.control
    omega
  exact (m.fence.keep _ (by omega) (.inl (by unfold PortStrips.base;omega))).trans
    ((app.ctrl _ (by omega) (by omega)).trans old.pointer)

theorem Stationed.renewed
    (a:Stationed t u R V s x (k::xs) bid f w routes rr num past d ds)
    (step:Bundle f.desk d f.mark ds U i j c)
    (inp:Inputs t u R f d ds w c k x s rr xs w.cs.length V)
    (wide:128≤header t)
    (post:Mounted sc u (latch f c (2*k) (2*k+1)) (w.folder f.desk c (2*k) (2*k+1)))
    (out:Printed t u R f d ds w c k x y s s₁ s₂ rr xs r q V)
    (early:Earlier t u x y)
    (app:Appended t u R y z s₂ rr f d ds w c k routes num past)
    (m:Drift t u R z v) (board:PortStrips.Board t u R (aliasAfter f.desk d c k) v) :
    Resident t u R (note V u.n s f.desk d ds c k r q) s₂ v xs bid
      (latch f c (2*k) (2*k+1)) (w.folder f.desk c (2*k) (2*k+1))
      (extend f.desk w c routes):=by
  have b:=app.ready.plan
  have order:=PortScanArena.order t u
  have pin:=b.arena.above
  have p:=banners b.space early (fun i h l=>app.lower i h (by omega)) a.flags
  have mask:=m.safe.mask b.arena
  obtain ⟨x₁,x₂,first,trail,_,cover⟩:=out.history
  have pos:=a.strips.pos
  have fresh:=out.view step inp.fresh
  have moved:(latch f c (2*k) (2*k+1)).desk.shelf.B=f.desk.shelf.B:=
    (Shelf.basis (s:=f.desk.shelf) (d:=f.desk.tag c (2*k) (2*k+1))).1
  have off:∀l∈(w.folder f.desk c (2*k) (2*k+1)).cs,
      bud (w.folder f.desk c (2*k) (2*k+1)) l<physical u.n:=by
    have axes:∀i∈(latch f c (2*k) (2*k+1)).desk.shelf.axes,i<physical u.n:=by
      rw [←fresh.shelf];exact b.bound
    intro l ml
    obtain ⟨u₀,u₁⟩:=post.st.escrow.toNetwork.axes ml
    unfold bud;split
    · exact axes _ u₁
    exact axes _ u₀
  refine ⟨_,_,_,_,_,m.file wide app.ready,
    (out.stock.keep app.pool).keep (fun _ lo hi=>mask.keep _ (by omega) hi (by omega)),
    m.loc pos app.loc,m.locked pos off app.locked,m.cache pos app.ready.bank.link app.cached,
    fresh,?_,m.signed b app.signed,a.cells out app m,
    m.safe.res.trans (app.res.trans (cover.frame.res.trans
      (trail.res.trans (first.protected₀.res.trans a.empty)))),app.slotted,board,?_,cover.stamp,a.area⟩
  · intro i mi
    rw [←fresh.shelf] at mi
    exact m.deep app.deep i mi
  unfold Flags
  rw [moved]
  exact m.flags b.arena p

#print axioms Stationed.cells
#print axioms Stationed.renewed
end PortEpoch.Physical.Recut
