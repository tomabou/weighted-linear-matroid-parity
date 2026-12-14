import PortChartRecutPost
import BoardChronicleRecutTariff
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

def ignite (a:Recipe .rect (2*K) (4*K+1)) :=
  ((stash a.tab ;;ₚ routine a true) ;;ₚ append a.tab) ;;ₚ mount a.tab

def igniteFee (a:Recipe .rect (2*K) (4*K+1)) (n m h q:Nat) :=
  ((220*physical n+67+routineFee a n m h q)+5329*physical n)+(554*physical n+121)

theorem Held.igniteRun (a:Recipe .rect (2*K) (4*K+1))
    (pre:Held a.tab u R r p (k::xs) rr s x w num past routes f d ds)
    (flags:Flags a.tab u bid f x) (stamp:Stamp u f V s (k::xs))
    (area:control a.tab u.n+17≤R)
    (app:Turnstile sc u f w) (tree:Fork app.corner.family r p (conduit r legs))
    (apart:ParityGuard.Outside f.desk.s.g r p) (hot:x.index 36≠0)
    (mir:Mirror f w routes) (lib:Library u f w routes storage)
    (small:2*k+1<physical u.n) (nd:(k::xs).Nodup)
    (fr:f.desk.shelf.Fresh (f.desk.tag (conduit r legs) (2*k) (2*k+1)))
    (wide:128≤header a.tab) :
    ∃ y s₁ s₂ h q, Runs sc u (ignite a) x y
      (igniteFee a u.n (observed d ds (conduit r legs) (physical u.n)).length h q) ∧
      (∃z₁ z₂, Issued a.tab u R f.desk d f.mark ds (conduit r legs) k z₁ z₂ s s₁ s₂ rr xs h q) ∧
      Resident a.tab u R (note V u.n s f.desk d ds (conduit r legs) k h q) s₂ y xs bid
        (latch f (conduit r legs) (2*k) (2*k+1))
        (w.folder f.desk (conduit r legs) (2*k) (2*k+1))
        (extend f.desk w (conduit r legs) routes):=by
  have buds:∀l∈w.cs,bud w l<physical u.n:=by
    have axes:∀i∈f.desk.shelf.axes,i<physical u.n:=by
      rw [←pre.view.shelf];exact pre.ready.plan.bound
    intro l ml
    obtain ⟨u₀,u₁⟩:=app.escrow.toNetwork.axes ml
    unfold bud;split
    · exact axes _ u₁
    exact axes _ u₀
  have stem:f.desk.s.before (conduit r legs)=some r:=by simp [Book.before,conduit,Cutout.parent]
  have tie:=(_root_.of_decide_eq_true (pre.flag.mp hot)).1
  have settled:=(app.fold tree stem fr apart tie).1
  have A₀:Shell u f.desk.shelf w:=
    ⟨app.table,app.escrow.layout,app.stock.cab.top,app.escrow.own,app.escrow.real⟩
  have A₁:Shell u (f.desk.clip (conduit r legs) (2*k) (2*k+1)).shelf
      (w.folder f.desk (conduit r legs) (2*k) (2*k+1)):=
    ⟨settled.st.armed.ready.table,settled.st.escrow.layout,settled.stock.cab.top,
      settled.st.escrow.own,settled.st.escrow.real⟩
  obtain ⟨z₀,save,b,left,right,fixed⟩:=
    (pre.stationed flags stamp area).stashRun sc wide pre.stem pre.exit buds
  obtain ⟨step,inp⟩:=b.inspectInputs app tree mir lib small nd fr
  obtain ⟨z₁,s₁,s₂,h,q,main,out,early⟩:=step.routineRunPrefix a sc true inp wide
      (Prod.ext left right)
  obtain ⟨z₂,files,done⟩:=out.appendRun step sc inp wide A₀ A₁ b.ready.bank.toHome
    b.ready.bank.keys b.locked b.slotted b.cached fixed
  obtain ⟨y,mount,m,board⟩:=b.mountRun sc step inp wide fixed out done
  obtain ⟨_,_,_,_,_,cover⟩:=out.history
  obtain ⟨v,iss⟩:=cover.issued
  exact ⟨_,_,_,_,_,((save.seq main).seq files).seq mount,⟨v,z₁,iss⟩,
    b.renewed step inp wide settled out early done m board⟩

theorem igniteBound (a:Recipe .rect (2*K) (4*K+1)) (n m h q:Nat) (hn:0<n) :
    igniteFee a n m h q≤(budget a n m h q+extra (physical n) m)+20000*physical n:=by
  have floor:64≤physical n:=by unfold physical;omega
  unfold igniteFee routineFee primeFee recolorFee pressFee pigmentFee fountainFee rowCost
    PortClip.openFee PortArm.Donor.allowance PortArm.cost extra
  omega

theorem shrinkBound (t:Table) (n:Nat) (hn:0<n) :
    shrinkFee t n≤inspectFee t n+720*physical n:=by
  have floor:64≤physical n:=by unfold physical;omega
  unfold shrinkFee collapseFee heatFee
  omega

#print axioms Held.igniteRun
#print axioms igniteBound
#print axioms shrinkBound
end PortEpoch.Physical.Recut
