import PortChartRecutPrimed

/-! Replace old owners only after the role words and archive record are
finished. This establishes the exact mask input consumed by the rank
primitive on the alias desk. -/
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


structure Fitted (t:Table) (u:Input F P) (R:Nat) (x:Ctrl F P) (s:Store F)
    (rr:Roster) (a d:Desk F P) (ds:Nat→Option Nat) (c:Cutout) (k:Nat) (xs:List Nat) : Prop where
  base:Base t u R x s rr (k::xs)
  parent:x.index 24=PortRoster.Stem.encode (d.s.before c)
  gate:x.index 25=d.s.mouth c
  mask:PortClip.mask t u (d.tag c (2*k) (2*k+1)).inside x
  shipment:Shipment u R x d ds c k
  words:Words u.n R x (a.clip c (2*k) (2*k+1))

theorem Primed.fit (v:Primed t u R x s rr a d ds c k xs) (sc:Scalars P) :
    ∃y,Runs sc u (PortArm.apply t) x y (PortArm.cost (physical u.n)) ∧
      Rated t u R x y ∧ Fitted t u R y s rr a d ds c k xs := by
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
  refine ⟨z,g,Rated.apply f,v.base.move f.protected,
    (f.arg ar _ (by decide) (by decide)).trans v.parent,
    (f.arg ar _ (by decide) (by decide)).trans v.gate,
    marks,⟨dir,?_,v.cargo.copy (fun j l _=>free _ (by
      unfold PortArm.Donor.bank;unfold PortArm.Donor.head at l;omega))⟩,?_⟩
  · exact fun j hj=>(free _ (Nat.le_add_right _ _)).trans (v.tags j hj)
  intro i mi
  exact (free _ (by unfold PortArm.Donor.bank mark bank;omega)).trans (v.words _ mi)

theorem Base.low (v:Base t u R x s rr xs)
    (same:∀i,i<10 ∨ 23<i→y.index i=x.index i) (mem:y.field=x.field) (res:y.result=x.result) :
    Base t u R y s rr xs := by
  let z := {y with value:=x.value}
  have g:Protected t u R x z:=by
    have:=PortFreshBank.before t u
    exact ⟨fun _ lo _ _=>same _ (by omega),fun i _=>congrFun mem _,fun _ _ _=>rfl,res⟩
  have w:=v.move g
  have ar:=w.arena
  have a:=w.space
  exact ⟨w.buffer,⟨ar.above,ar.safe,ar.first,ar.last⟩,
    ⟨⟨a.dim,a.pairs,a.small,a.room⟩,a.rank,a.high,a.even,a.legal⟩,w.encoded,w.stored.keep (fun _ _ _=>rfl)⟩

theorem Fitted.low (v:Fitted t u R x s rr a d ds c k xs)
    (same:∀i,i<10 ∨ 23<i→y.index i=x.index i) (mem:y.field=x.field) (res:y.result=x.result) :
    Fitted t u R y s rr a d ds c k xs := by
  have lo:=(PortArm.room v.base.arena).2.1
  have order:=PortScanArena.order t u
  have qbase:=PortFreshBank.before t u
  refine ⟨v.base.low same mem res,(same _ (by decide)).trans v.parent,
    (same _ (by decide)).trans v.gate,
    fun i h=>(same _ (by omega)).trans (v.mask i h),
    ⟨v.shipment.dir.copy (fun _ bd _=>same _ (by unfold mark at bd;omega)),
     fun j m=>(same _ (by unfold PortArm.Donor.bank mark;omega)).trans (v.shipment.tags j m),
     v.shipment.cargo.copy (fun _ bd _=>same _ (by unfold PortArm.Donor.head mark at bd;omega))⟩,
    fun i h=>(same _ (by unfold bank;omega)).trans (v.words i h)⟩

#print axioms Primed.fit
#print axioms Base.low
#print axioms Fitted.low
end PortEpoch.Physical.Recut
