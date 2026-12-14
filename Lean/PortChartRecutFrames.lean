import PortChartRecutRoutine
import PortOwnerFrame
import PortEpochCleanFree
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

open PortOwnerView (Fence index)
open PortEpoch.Physical.Reader.Clean (stripe Available)
open PortGauge.Reroll (control)
open PortSeat (freshMask freshStripe)

theorem laneLimit (hn:0<u.n) (R:Nat) :
    vault u.n R+8*(physical u.n*physical u.n)≤limit u.n R := by
  have e:=Nat.mul_le_mul_left (physical u.n) (Nat.le_mul_of_pos_right (physical u.n)
    (FiveBound.width_pos (n:=u.n) hn))
  unfold limit PortScanGrow.capacity PortScanGrow.factor vault
  rw [Nat.mul_comm (width u.n) 1024,Nat.mul_left_comm (physical u.n) 1024,
    Nat.mul_left_comm (physical u.n) 1024]
  omega

variable (out:Printed t u R f d ds w c k x y s s₁ s₂ rr xs r q V)
include out

theorem Printed.stock : Stored t u y xs := by
  obtain ⟨_,_,_,_,_,final⟩:=out.history
  obtain ⟨_,iss⟩:=final.issued
  exact iss.base.stored

theorem Printed.small : 2*k+1<physical u.n := by
  obtain ⟨_,_,_,_,_,final⟩:=out.history
  exact final.frame.small

theorem Printed.view (o:Bundle f.desk d f.mark ds U i j c)
    (fresh:f.desk.shelf.Fresh (f.desk.tag c (2*k) (2*k+1))) :
    AwakeView (latch f c (2*k) (2*k+1)).desk (aliasAfter f.desk d c k)
      (latch f c (2*k) (2*k+1)).mark (Response.fuse.next d c (2*k+1) ds) :=
  o.awake fresh

theorem Printed.prefix (ar:Arena t u R x) (i:Nat)
    (lo:top t u≤i) (before:i<mark u.n R) : y.index i=x.index i := by
  obtain ⟨x₁,x₂,first,edit,_,final⟩:=out.history
  have ar₂:=(first.protected₀.arena ar)
  have sm:=final.frame.small
  have high:=(place R sm).lower
  obtain ⟨l,m,_,b⟩:=PortScanArena.below t u
  have lo₀:=StencilPivotWindow.ceiling t
  have mid:=first.fixed _ lo (.inl before) (.inl (by unfold mark at before;unfold bank;omega))
  have origin:=edit.bank sm i (by unfold fixed;omega) (by unfold mark at before;omega)
  have size:=edit.bank sm (header t+1) (by unfold fixed;omega) (by have:=ar.above;omega)
  have lim:=(place R sm).endZone
  unfold depot at lim
  have safe:=ar₂.safe
  exact (final.frame.fixed i lo (by unfold mark at before;omega) (.inl before)).trans (origin.trans mid)

theorem Printed.strips (ar:Arena t u R x) (i:Nat)
    (lo:R+32*physical u.n≤i) (hi:i<R+56*physical u.n) :
    y.index i=x.index i :=
  out.prefix ar i (by have:=ar.above;omega) (by unfold mark;omega)

theorem Printed.stash (ar:Arena t u R x) :
    y.index (R+55*physical u.n)=x.index (R+55*physical u.n) :=
  out.strips ar _ (by omega) (by have:=out.small;omega)

theorem Printed.over (ar:Arena t u R x) (i:Nat)
    (lo:bank u.n R+physical u.n≤i) (hi:i<vault u.n R) : y.index i=x.index i := by
  obtain ⟨x₁,x₂,first,edit,_,final⟩:=out.history
  have ar₂:=first.protected₀.arena ar
  have sm:=final.frame.small
  have high:=(place R sm).lower
  have up:=ar.above
  obtain ⟨l,m,_,b⟩:=PortScanArena.below t u
  have lo₀:=StencilPivotWindow.ceiling t
  have mid:=first.high ar i lo
  unfold bank at lo
  have origin:=edit.bank sm i (by unfold fixed;omega) hi
  have size:=edit.bank sm (header t+1) (by unfold fixed;omega) (by omega)
  have lim:=(place R sm).endZone
  unfold depot at lim
  have safe:=ar₂.safe
  exact (final.frame.fixed i (by omega) (by omega) (.inr (by unfold mark;omega))).trans
    (origin.trans mid)

theorem Printed.higher (ar:Arena t u R x) (i:Nat)
    (lo:stripe u.n R≤i) (hi:i<vault u.n R+8*(physical u.n*physical u.n)) : y.index i=x.index i := by
  obtain ⟨x₁,x₂,first,edit,_,final⟩:=out.history
  have ar₂:=first.protected₀.arena ar
  have sm:=final.frame.small
  have up:=ar.above
  obtain ⟨l,m,_,b⟩:=PortScanArena.below t u
  have lo₀:=StencilPivotWindow.ceiling t
  obtain ⟨pos,_,high,_,_,dest,_,e,f₀,_,g,_⟩:=place R sm
  unfold depot at f₀ g
  unfold stripe at lo
  have mid:=first.high ar i (by unfold bank;omega)
  have origin:=edit.same i (by unfold fixed;omega) (by omega) (by omega) (by omega)
  have size:=edit.bank sm (header t+1) (by unfold fixed;omega) (by omega)
  have lim:=laneLimit (u:=u) (by unfold physical at pos;omega) R
  have safe:=ar₂.safe
  exact (final.frame.fixed i (by omega) (by omega) (.inr (by unfold mark;omega))).trans
    (origin.trans mid)

theorem Printed.owner (ar:Arena t u R x) (i:Nat)
    (hi:Fence (physical u.n) R (vault u.n R) i) : y.index i=x.index i := by
  have sm:=out.small
  have high:=(place R sm).lower
  rcases hi with h|h|⟨l,u₁⟩
  · exact out.over ar _ (by unfold bank;unfold index at h;omega) (by unfold index at h;omega)
  · exact out.over ar _ (by unfold bank;unfold index at h;omega) (by unfold index at h;omega)
  exact out.higher ar i (by unfold stripe;omega) u₁

theorem Printed.area (ar:Arena t u R x) (early:top t u≤control t u.n+17)
    (bound:control t u.n+17≤R) :
    y.index (control t u.n+17)=x.index (control t u.n+17) :=
  out.prefix ar _ early (by have:=out.small;unfold mark;omega)

theorem Printed.cold (ar:Arena t u R x) (early:top t u≤control t u.n+17)
    (bound:control t u.n+17≤R) (p:Available t u R x w) : Available t u R y w := by
  refine ⟨p.toDense.move ?_,(out.area ar early bound).trans p.pointer⟩
  intro i lo hi
  have sm:=out.small
  have big:=Nat.le_mul_of_pos_right (physical u.n) (show 0<physical u.n by omega)
  exact out.higher ar i lo (by unfold stripe at hi;omega)

#print axioms laneLimit
#print axioms Printed.stock
#print axioms Printed.small
#print axioms Printed.view
#print axioms Printed.prefix
#print axioms Printed.strips
#print axioms Printed.stash
#print axioms Printed.over
#print axioms Printed.higher
#print axioms Printed.owner
#print axioms Printed.area
#print axioms Printed.cold
end PortEpoch.Physical.Recut
