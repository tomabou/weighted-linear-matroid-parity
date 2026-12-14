import PortChartRecutCold
import PortChartRecutIgnite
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

local notation "FR" => (Frontline.mk z₀.desk ms pool)
local notation "CUT" => (conduit r legs)

def finishCmd (a:Recipe .rect (2*K) (4*K+1)) :=
  block [.lit 10 0] ;;ₚ fork (.le 36 10) skip (ignite a)

theorem Held.finish (a:Recipe .rect (2*K) (4*K+1))
    (pre:Held a.tab u R r p (k::xs) rr s x w num past routes FR d ds)
    (flags:Flags a.tab u bid FR x) (stamp:Stamp u FR V s (k::xs))
    (area:control a.tab u.n+17≤R)
    (app:Turnstile sc u FR w) (tree:Fork app.corner.family r p CUT)
    (apart:ParityGuard.Outside z₀.desk.s.g r p)
    (mir:Mirror FR w routes) (lib:Library u FR w routes storage)
    (small:2*k+1<physical u.n) (nd:(k::xs).Nodup)
    (fresh:Y.result.spent=true → z₀.desk.shelf.Fresh (z₀.desk.tag CUT (2*k) (2*k+1)))
    (wide:128≤header a.tab)
    (actual:Y=Pocket.put z₀ ms pool w kids legs r p (2*k) (2*k+1) routes)
    (coldCost:Y.result.spent=false→reward E=reward D+1)
    (hotCost:Y.result.spent=true→reward D+1+2*((CUT).keys z₀.desk.s.g.block).length+2≤reward E)
    (prior:Extends V₀ V) (more:V₀.log.outer.length<V.log.outer.length)
    (resets:V₀.resets≤V.resets) :
    ∃y V' s' e₀,Runs sc u (finishCmd a) x y e₀ ∧
      Resident a.tab u R V' s' y (remains Y.result.spent k xs) bid
        Y.result.front Y.result.book Y.pages ∧
      Supplement u.n D E V V' ∧ ∃e₁, e₀≤e₁+30000*physical u.n ∧
        e₁≤surcharge a * cost (diff (spent u.n V') (spent u.n V₀))
          (rent u.n (kernel a u.n)):=by
  have pos:=pre.strips.pos
  have floor:64≤physical u.n:=by unfold physical;omega
  have buds:∀l∈w.cs,bud w l<physical u.n:=by
    have axes:∀i∈z₀.desk.shelf.axes,i<physical u.n:=by
      have eq:d.shelf=z₀.desk.shelf:=pre.view.shelf
      rw [←eq];exact pre.ready.plan.bound
    intro l ml
    obtain ⟨u₀,u₁⟩:=app.escrow.toNetwork.axes ml
    unfold bud;split
    · exact axes _ u₁
    exact axes _ u₀
  let b:=setI x 10 0
  have setup:Runs sc u (block [.lit 10 0]) x b 1:=straight sc u x _
  obtain ⟨start,keys⟩:=pre.zero wide flags buds
  have hot:b.index 36≠0 ↔ Log.mustFold z₀.desk p r=true:=start.flag
  have guard:test b (.le 36 10) ↔ b.index 36=0:=by
    rw [test,show b.index 10=0 from rfl];omega
  by_cases go:b.index 36=0
  · have off:Log.mustFold z₀.desk p r=false:=Bool.eq_false_iff.mpr (fun h=>hot.mpr h go)
    obtain ⟨nos,f₀,w₀,r₀⟩:=afterFalse actual off
    refine ⟨b,V,s,_,setup.seq (Runs.yes (guard.mpr go) (Runs.skip sc u b) (ignite a)),
      ?_,Supplement.none V u.n (by have:=coldCost nos;omega),0,by omega,Nat.zero_le _⟩
    rw [f₀,w₀,r₀,nos]
    exact start.resident keys stamp area
  obtain ⟨yes,f₁,w₁,r₁⟩:=afterTrue actual (hot.mp go)
  obtain ⟨y,s₁,s₂,h,q,run,⟨z₁,z₂,iss⟩,next⟩:=start.igniteRun a keys stamp area app tree
    apart go mir lib small nd (fresh yes) wide
  let W:=note V u.n s z₀.desk d ds CUT k h q
  have plus:Supplement u.n D E V W:=
    Supplement.add V u.n s z₀.desk d ds CUT k h q (by have:=hotCost yes;omega)
  have add:=plus.extendsBook
  have newer:Extends V₀ W:=⟨prior.same.trans add.same,prior.edits.trans add.edits,
    prior.reads.trans add.reads,prior.outer.trans add.outer,prior.inner.trans add.inner⟩
  have eq:Extends W W:=
    ⟨rfl,List.prefix_refl _,List.prefix_refl _,List.prefix_refl _,List.prefix_refl _⟩
  have due:=iss.act.funded (V:=V) (ds:=ds) (q:=q) (T:=W) a pos prior resets eq
    (Nat.le_refl _) newer (by rw [plus.outer];exact more)
  let m:=(observed d ds CUT (physical u.n)).length
  refine ⟨y,W,s₂,_,setup.seq (Runs.no (fun e=>go (guard.mp e)) run skip),?_,plus,
    budget a u.n m h q+extra (physical u.n) m,?_,due⟩
  · rw [f₁,w₁,r₁,yes]
    exact next
  have bnd:=igniteBound a u.n m h q pos
  change 1+(igniteFee a u.n m h q+2)≤_
  omega

#print axioms Held.finish
end PortEpoch.Physical.Recut
