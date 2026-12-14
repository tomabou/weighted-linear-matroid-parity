import PortChartRecutInputs
import PortChartReleaseInspect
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

open PortRoster (Layout Slot)
open PortChart.Replay (Untouched)
open PortEpoch.Physical.Schur (inspect inspectRun inspectFee target Readback)
open PortChart.Exit.Sweeper (Realized)
open BoardCalendar (Log conduit)
open BoardWalk (Legs)

def lastRole (t:Table) := PortRoster.prep t ;;ₚ block [.mov 13 35] ;;ₚ PortRoster.prepare
theorem lastRoleRun (sc : Scalars P) (lay : PortRoster.Layout t u x) (v : PortRoster.Encoded t u rr x)
    (ptr:x.index 35=p) (lo:p<physical u.n) :
    ∃ y, Runs sc u (lastRole t) x y (49*physical u.n+31) ∧ Untouched x y 10 21 ∧
      PortRoster.Keys y ∧ y.index 19=(rr p).code := by
  obtain ⟨w,b,f,a⟩ := PortRoster.prepRun sc lay
  let z := setI w 13 (w.index 35)
  have mov : Runs sc u (block [.mov 13 35]) w z 1 := straight sc u w _
  have keep : Untouched x z 10 21 :=
    ⟨fun k l=>(set_ne w _ (by omega)).trans (f.same k l),f.field,f.val,f.res⟩
  have ks : PortRoster.Keys z := ⟨a.zero,a.one,a.two,a.three⟩
  have got : z.index 13=p := (f.same 35 (by decide)).trans ptr
  obtain ⟨l,d,h,keys,_,e⟩ := PortRoster.prepareRun sc (v.scratch keep) ks a.memory got lo
  have keep' : Untouched x l 10 21 :=
    ⟨fun i w=>(h.same _ (by omega) (by omega) (by omega)).trans (keep.same i w),
      h.field.trans keep.field,h.val.trans keep.val,h.res.trans keep.res⟩
  exact ⟨l,(b.seq (mov.seq d)).mono (by unfold physical at *;omega),keep',keys,e⟩



def differ (a b:Slot) :=
  if Slot.rows false a=Slot.rows false b then block [.lit 36 0] else block []

def compareLast (t:Table) (a:Slot) := lastRole t ;;ₚ PortRoster.choose (differ a)
def compareSides (t:Table) := Schur.prepare t ;;ₚ PortRoster.choose (compareLast t)

structure Smaller (x y:Ctrl F P) : Prop where
  same:∀i,i<10∨21<i→i≠36→y.index i=x.index i
  val:y.value=x.value
  mem:y.field=x.field
  res:y.result=x.result

theorem compareLastRun (sc:Scalars P) (lay:PortRoster.Layout t u x) (v:PortRoster.Encoded t u rr x)
    (a:Slot) (end₀:x.index 35=p) (lo:p<physical u.n) :
    ∃ y,Runs sc u (compareLast t a) x y (49*physical u.n+40) ∧ Smaller x y ∧
      y.index 36=(if Slot.rows false a=Slot.rows false (rr p) then 0 else x.index 36) := by
  obtain ⟨z,start,h,key0,tag⟩:=lastRoleRun sc lay v end₀ lo
  have branch:∃ y,Runs sc u (differ a (rr p)) z y 1 ∧ Smaller z y ∧
      y.index 36=(if Slot.rows false a=Slot.rows false (rr p) then 0 else z.index 36):=by
    unfold differ
    by_cases b:Slot.rows false a=Slot.rows false (rr p)
    · rw [ite_eq_left b,ite_eq_left b]
      exact ⟨_,straight sc u z [.lit 36 0],⟨fun _ _ ne=>set_ne _ _ ne,rfl,rfl,rfl⟩,rfl⟩
    rw [ite_eq_right b,ite_eq_right b]
    exact ⟨_,(Runs.skip sc u z).mono (by decide),⟨fun _ _ _=>rfl,rfl,rfl,rfl⟩,rfl⟩
  obtain ⟨y,run,g,e⟩:=branch
  rw [←Slot.decode (rr p),←tag] at run
  have fin:=PortRoster.chooseRun (f:=differ a) key0 run
  rw [h.same 36 (by decide)] at e
  exact ⟨y,start.seq fin,⟨fun j l n=>(g.same j l n).trans (h.same j l),
    g.val.trans h.val,g.mem.trans h.field,g.res.trans h.res⟩,e⟩

theorem compareSidesRun (sc:Scalars P) (lay:PortRoster.Layout t u x) (v:PortRoster.Encoded t u rr x)
    (stem:x.index 32=r) (end₀:x.index 35=p) (lb:r<physical u.n) (lo:p<physical u.n) :
    ∃ y,Runs sc u (compareSides t) x y (98*physical u.n+79) ∧ Smaller x y ∧
      y.index 36=(if Slot.rows false (rr r)=Slot.rows false (rr p) then 0 else x.index 36) := by
  obtain ⟨z,start,h,key0,tag⟩:=Schur.prepareRun sc lay v stem lb
  have lay₁:=(PortRoster.Frame.scratch h t u).layout lay
  obtain ⟨y,run,g,e⟩:=compareLastRun sc lay₁ (v.scratch h) (rr r)
    ((h.same 35 (by decide)).trans end₀) lo
  rw [←Slot.decode (rr r),←tag] at run
  have fin:=PortRoster.chooseRun (f:=compareLast t) key0 run
  rw [h.same 36 (by decide)] at e
  exact ⟨y,(start.seq fin).mono (by omega),⟨fun j l n=>(g.same j l n).trans (h.same j l),
    g.val.trans h.val,g.mem.trans h.field,g.res.trans h.res⟩,e⟩

#print axioms lastRoleRun
#print axioms compareLastRun
#print axioms compareSidesRun
end PortEpoch.Physical.Recut
