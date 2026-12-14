import PortChartRecutHeld
import PortChartRecutShrink
import PortEpochBirthDrift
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

def shrinkHeat (t:Table) := collapse t ;;ₚ heat t
def shrinkFee (t:Table) (n:Nat) := collapseFee n + heatFee t n

theorem smaller
    (v:Promoted t u R S r γ p k legs xs rr s x w num past routes f.desk d f.mark ds)
    (buds:∀l∈(forgetKey w k).cs,bud (forgetKey w k) l<physical u.n)
    (cold:Available t u R x (forgetKey w k))
    (start:vault u.n R≤S) (floor:control t u.n+17≤R) (wide:128≤header t)
    (m:Changed u.n R x y) :
    Promoted t u R S r γ p k legs xs rr s y w num past routes f.desk d f.mark ds ∧
      Available t u R y (forgetKey w k) := by
  have low:=(PortRole.space v.ready.plan.arena wide).2.2
  have j:Drift t u R x y:=drift wide low m.fence
  have hi:=v.ready.bank.space.upper
  have floor₀:=v.ready.bank.space.nonzero
  have pos:=Nat.lt_of_lt_of_le v.ready.plan.space.legal.1 v.ready.plan.space.legal.2
  have lowReg (i) (l:30≤i) (h:i≤35):y.index i=x.index i :=
    m.keep _ (by omega) (by omega) (.inl (by unfold PortStrips.base;omega))
  have highReg (i) (l:vault u.n R≤i):y.index i=x.index i :=
    m.keep _ (by omega) (by omega) (.inr (by unfold PortStrips.output;omega))
  have below:=PortFreshBank.controlBound t u v.ready.plan.space.legal.2
  have cr:=PortFreshBank.controlWide t u.n wide
  have start₀:=PortFreshBank.before t u
  refine ⟨⟨j.file wide v.ready,⟨(lowReg _ (by decide) (by decide)).trans v.post.left,
    (lowReg _ (by decide) (by decide)).trans v.post.right,
    (lowReg _ (by decide) (by decide)).trans v.post.stem,
    (lowReg _ (by decide) (by decide)).trans v.post.gate,
    (lowReg _ (by decide) (by decide)).trans v.post.tip,
    (lowReg _ (by decide) (by decide)).trans v.post.mate,
    v.post.source.copy (fun i l _=>highReg i (by omega))⟩,
    v.stored.keep (fun i l h=>m.keep _ (by omega) (by omega) (.inl (by unfold PortStrips.base;omega))),
    j.loc pos v.loc,j.locked pos buds v.locked,j.cache pos v.ready.bank.link v.cached,
    v.view,j.deep v.deep,j.signed v.ready.plan v.signed⟩,
    cold.toDense.move (fun i l _=>highReg i (by unfold stripe at l;omega)),
    (m.keep _ (by omega) (by omega) (.inl (by unfold PortStrips.base;omega))).trans cold.pointer⟩

theorem shrinkHeatRun (sc:Scalars P)
    (v:Promoted t u R S r γ p k legs xs rr s x w num past routes f.desk d f.mark ds)
    (app:Turnstile sc u f (forgetKey w k))
    (tree:Fork app.corner.family r p (conduit r legs))
    (mat:Match f.desk s)
    (buds:∀l∈(forgetKey w k).cs,bud (forgetKey w k) l<physical u.n)
    (cold:Available t u R x (forgetKey w k))
    (empty:x.result=[]) (sl:Slotted u.n (forgetKey w k) num)
    (prior:PortStrips.Board t u R a x) (wide:128≤header t)
    (pair:Paired w) (mk:k∈w.cs) (nd:w.cs.Nodup)
    (ps:a.shelf.Sparse) (bd:∀i∈a.shelf.axes,i<physical u.n)
    (D:a.shelf.D=w.ds.map Prod.fst) (E:a.shelf.E=w.ds.map Prod.snd)
    (B:f.desk.shelf.B=a.shelf.B) (N₀:f.desk.shelf.N=a.shelf.N)
    (start:vault u.n R≤S) (floor:control t u.n+17≤R) (banks:Flags t u bid f x) :
    ∃ y,Runs sc u (shrinkHeat t) x y (shrinkFee t u.n) ∧
      Held t u R r p xs rr s y (forgetKey w k) num past routes f d ds ∧ Flags t u bid f y:=by
  have low:=(PortRole.space v.ready.plan.arena wide).2.2
  have layout:=app.escrow.layout
  obtain ⟨z,run,h,board⟩:=shrinkRun sc prior v.ready.plan low pair mk nd ps bd D E
    (by rw [v.view.shelf];exact layout.1) (by rw [v.view.shelf];exact layout.2)
    (by rw [v.view.shelf,B]) (by rw [v.view.shelf,N₀]) v.post.tip
  obtain ⟨m,del⟩:=smaller v buds cold start floor wide h
  obtain ⟨y,fire,safe,held⟩:=heated sc m app tree mat buds del (h.res.trans empty) sl board wide
  exact ⟨_,run.seq fire,held,safe.banks ((drift wide low h.fence).flags v.ready.plan.arena banks)⟩

#print axioms smaller
#print axioms shrinkHeatRun
end PortEpoch.Physical.Recut
