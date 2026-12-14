import PortChartRecutInputs
import PortChartReleaseInspect
import PortDoorResult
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


open PortChart.Replay (jumped hopRun)
open PortDoorExec (Fade comparePrice compareRun)
open PortDeadlineMerge (key)
open ParityPrice (Lex)

def addresses (t:Table) := PortRoster.prep t ;;ₚ
  ((block [.mov 12 10,.mov 14 10] ;;ₚ hop 12 35 2) ;;ₚ hop 14 32 2)

theorem addressesRun (sc : Scalars P) (lay:PortRoster.Layout t u x)
    (stem:x.index 32=r) (last:x.index 35=p) (lb:r<physical u.n) (lo:p<physical u.n):
    ∃ y,Runs sc u (addresses t) x y (55*physical u.n+31) ∧ Untouched x y 10 21 ∧
      y.index 12=ptr (queueBase t u) p ∧ y.index 14=ptr (queueBase t u) r := by
  obtain ⟨w,g,f,o⟩:=PortRoster.prepRun sc lay
  let a:=after sc w [.mov 12 10,.mov 14 10]
  let b:=jumped a 12 2 (a.index 35)
  let z:=jumped b 14 2 (b.index 32)
  have mov:Runs sc u (block [.mov 12 10,.mov 14 10]) w a 2:=straight sc u w _
  have L:=hopRun sc u a 12 35 2 (by decide) (by decide) (by decide)
  have R:=hopRun sc u b 14 32 2 (by decide) (by decide) (by decide)
  have ap:a.index 35=p:=(f.same 35 (by decide)).trans last
  have br:b.index 32=r:=(f.same 32 (by decide)).trans stem
  refine ⟨z,(g.seq ((mov.seq L).seq R)).mono (by unfold physical at *;omega),
    ⟨?_,f.field,f.val,f.res⟩,?_,?_⟩
  · intro i hi
    unfold z b a
    simp only [jumped,after,act]
    repeat rw [set_ne _ _ (by omega)]
    exact f.same i hi
  · change w.index 10+a.index 35*2=_
    rw [ap,o.left,ptr];omega
  change w.index 10+b.index 32*2=_
  rw [br,o.left,ptr];omega

def invertPrice : List Atom := [.mov 13 12,.inc 13,.mov 11 36,.lit 20 0,
  .subW (.reg 12) (.reg 12) (.reg 12),.subW (.reg 12) (.reg 12) (.ptr 14),
  .inc 14,.subW (.reg 13) (.reg 13) (.reg 13),.subW (.reg 13) (.reg 13) (.ptr 14)]

theorem invertRun (sc : Scalars P) (u : Input F P) (x:Ctrl F P)
    (pT:x.index 12=p) (rT:x.index 14=r) (high:13<r) :
    ∃ y,Runs sc u (block invertPrice) x y 9 ∧ Fade x y 10 21 ∧
      y.index 12=p ∧ y.index 13=p+1 ∧ y.index 11=x.index 36 ∧ y.index 20=0 ∧
      key y 12= -key x r := by
  refine ⟨_,straight sc u x invertPrice,⟨?_,?_,rfl,rfl⟩,pT,?_,rfl,rfl,?_⟩
  · intro i h
    simp [invertPrice,after,act,setI,put,setV,show i≠11 by omega,show i≠13 by omega,
      show i≠14 by omega,show i≠20 by omega]
  · intro i h
    simp [invertPrice,after,act,setI,put,setV,Adr.atReg,show i≠12 by omega,show i≠13 by omega]
  · change x.index 12+1=_
    rw [pT]
  have h : ∀a b:P,a-a-b= -b:=by intros;grind only
  simp [key,invertPrice,after,act,setI,put,setV,Adr.atReg,rT,h,
    show r≠12 by omega,show r+1≠12 by omega,show r+1≠13 by omega]
  all_goals rfl

def compareHeights (t:Table) := ((addresses t ;;ₚ block invertPrice) ;;ₚ comparePrice) ;;ₚ block [.mov 36 20]

structure Taylor (x y:Ctrl F P) : Prop where
  same:∀i,i<10∨21<i→i≠36→y.index i=x.index i
  val:∀i,i<12∨13<i→y.value i=x.value i
  mem:y.field=x.field
  res:y.result=x.result

theorem compareHeightsRun (sc:Scalars P) (lay:PortRoster.Layout t u x)
    (stem:x.index 32=r) (last:x.index 35=p) (lb:r<physical u.n) (lo:p<physical u.n):
    ∃ y,Runs sc u (compareHeights t) x y (55*physical u.n+48) ∧ Taylor x y ∧
      y.index 36=(if key x (ptr (queueBase t u) r)+key x (ptr (queueBase t u) p)=0
        then x.index 36 else 0) := by
  obtain ⟨u₁,start,f,px,rx⟩:=addressesRun sc lay stem last lb lo
  have base:= (PortRoster.bounds t u).2.2.1
  obtain ⟨u₂,inv,h,ip,iq,ij,iz,ik⟩:=invertRun sc u u₁ px rx (by unfold ptr;omega)
  have v:Fade x u₂ 10 21:=(Fade.fromSmall f).trans h
  rw [f.same 36 (by decide)] at ij
  rw [(Fade.fromSmall f).keyEq (by unfold ptr;omega)] at ik
  have test:=compareRun sc u u₂ ip iq
  have e:key u₂ (ptr (queueBase t u) p)=key u₂ 12 ↔
      key x (ptr (queueBase t u) r)+key x (ptr (queueBase t u) p)=0 := by
    rw [ik,v.keyEq (by unfold ptr;omega)]
    grind only
  simp only [e,ij] at test
  by_cases h₀:key x (ptr (queueBase t u) r)+key x (ptr (queueBase t u) p)=0
  · rw [ite_eq_left h₀] at test ⊢
    let w:=setI u₂ 20 (x.index 36)
    refine ⟨_,(((start.seq inv).seq test).seq (straight sc u w [.mov 36 20])).mono
      (by simp <;> omega),⟨?_,v.val,v.field,v.res⟩,rfl⟩
    intro i hi ne
    simp only [w,after,act]
    rw [set_ne _ _ ne,set_ne _ _ (by omega)]
    exact v.same _ hi
  rw [ite_eq_right h₀] at test ⊢
  refine ⟨_,(((start.seq inv).seq test).seq (straight sc u u₂ [.mov 36 20])).mono
    (by simp <;> omega),⟨?_,v.val,v.field,v.res⟩,iz⟩
  intro i hi ne
  simp only [after,act]
  rw [set_ne _ _ ne]
  exact v.same _ hi

#print axioms addressesRun
#print axioms invertRun
#print axioms compareHeightsRun
end PortEpoch.Physical.Recut
