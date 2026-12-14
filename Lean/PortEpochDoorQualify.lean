import PortEpochDoorPaint
import PortEpochDoorAtom
/-! Two-level constant-time direct-child test. The lane at slot+1
has temporarily been redirected to the physical disclosure row.
Only an immediate child takes the expensive paint branch. -/

namespace PortEpoch.Physical.Reader
open Lean.Grind ParityCode ParityPrice ParityMachine
open PortChart hiding physical
open PortBill (physical)
open PeelArray (Block)
open PortChart.Exit (Harvest)
open ParityBud (ends)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 405000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P}
  {i j k r N n A B T R g q p : Nat} {L M : List Nat}

open PortChart.Replay (hop)
open PortController (grand)
open ForestLine.Executable (Desk)
open PortEpoch.Physical.Sparse
open PortArm (slot owner pointer Directory)
variable {a : Desk F P}

open PortChart.Exit (Books)
variable {w : Books P} {S U V J : Nat} {lst ks : List Nat}

open PortGauge.Trim.Yard.Files (Home rootCell links)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena mark)
open PortRefresh (Plan)
open PortScrub (atStep atRun Step)
open StencilPort (header)
open PortFreshBank (Space)
open PortChart.Replay (Untouched)
open PortRoster (Roster)
open ParityPriceDigits (count)
variable {h : Harvest F P} {t : TensorBlocks.Table} {rr : Roster}
  {f past : Nat→Nat} {s : FiveStore.Store F} {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}

open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files.Repair (Authority)
open PortGauge.Trim.Yard.Files (priceAt masks)
open PortGauge.Reroll (control)
open PortFreshBank (top)
open PortArm.Donor (Tagged)
open PortSeat (Locator Hooks)

open PortGauge.Trim.Yard.Files (zeroCell Saved)
open PortOwnerView (View)
open ForestLine.Executable (Frontline Book)
open PortChart.Exit (RoundInvariant)
namespace Bit
variable {old : Frontline F P} {d : Desk F P} {ds : Nat→Option Nat} {δ : Lex P}
open PortOwnerView (Floor layer atlas)
open PortChart.Exit.Reopen (Shell)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
variable {C Z : Nat}


def routeBase := block [.get 11 35]
def routeFields : List Atom := [.get 15 11,.inc 15,.inc 11,.get 16 11,.inc 16]
def routeStep : List Atom := [.inc 11,.inc 11,.inc 11,.inc 11]
def routeTap : List Atom := [.get 14 11,.inc 14,.get 14 14,.get 14 14]
def route := routeBase ;;ₚ block routeFields ;;ₚ block routeStep ;;ₚ block routeTap
def qualify := route ;;ₚ equal 14 15 paint (equal 14 16 paint skip)

structure Label (x : Ctrl F P) (p N : Nat) (w : Books P) (j J : Nat) (yes : Bool) : Prop where
  bound : p+N≤J
  data : ∃ S U C,p+N≤S ∧ p+N≤U ∧ p+N≤C ∧ x.index J=S ∧ x.index S=(w.link j).1 ∧
    x.index (S+1)=(w.link j).2 ∧ x.index (S+5)=U ∧ x.index (U+1)=C ∧
    (yes=true↔x.index C=1+(w.link j).1 ∨ x.index C=1+(w.link j).2)

theorem Label.copy {yes:Bool} (c : Label x p N w j J yes)
    (keep : ∀ i,p+N≤i→y.index i=x.index i) : Label y p N w j J yes := by
  obtain ⟨s,u,z,l,m,h,r,f,g,b,d,e⟩:=c.data
  refine ⟨c.bound,s,u,z,l,m,h,(keep _ c.bound).trans r,(keep _ l).trans f,
    (keep _ (by omega)).trans g,(keep _ (by omega)).trans b,(keep _ (by omega)).trans d,?_⟩
  rw [keep _ h,e]

theorem routeRun (sc:Scalars P) (u:Input F P) (lo:128≤p)
    {yes:Bool} (c:Label x p N w j (x.index 35) yes) :
    ∃ y,Runs sc u route x y 14 ∧ Quiet x y 11 17 ∧
      (yes=true ↔ y.index 14=y.index 15 ∨ y.index 14=y.index 16) := by
  obtain ⟨s,m,a,l,e,d,r,f,g,b,n,o⟩:=c.data
  let v:=setI x 11 s
  have av:Quiet x v 11 17:=⟨rfl,rfl,rfl,fun _ _=>set_ne _ _ (by omega)⟩
  have cv : Runs sc u routeBase x v 1:=by
    have k:=straight sc u x [.get 11 35];rw [after,act,r] at k;exact k
  let w₀:=after sc v routeFields
  have aw:Quiet v w₀ 11 17:=qblock sc v routeFields (by decide)
  have left:w₀.index 15=1+(w.link j).1:=by
    change v.index s+1=_
    rw [av.same _ (by omega),f,Nat.add_comm]
  have right:w₀.index 16=1+(w.link j).2:=by
    change (setI (setI (setI v 15 (v.index s)) 15 (v.index s+1)) 11 (s+1)).index (s+1)+1=_
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega)]
    rw [av.same _ (by omega),g,Nat.add_comm]
  let z:=after sc w₀ routeStep
  have az:Quiet w₀ z 11 12:=qblock sc w₀ routeStep (by decide)
  have ptr:z.index 11=s+5:=rfl
  have mid:Quiet x z 11 17:=(av.trans aw).trans
    ⟨az.vals,az.field,az.res,fun _ _=>az.same _ (by omega)⟩
  have read : z.index (z.index 11)=m:=by rw [ptr,mid.same _ (by omega),b]
  let y:=after sc z routeTap
  have ay:Quiet z y 14 15:=qblock sc z routeTap (by decide)
  have val:y.index 14=x.index a:=by
    let v₀:=setI (setI z 14 m) 14 (m+1)
    have step : v₀.index (m+1)=a:=by
      unfold v₀;rw [set_ne _ _ (by omega),set_ne _ _ (by omega),mid.same _ (by omega),n]
    change (after sc (setI z 14 (z.index (z.index 11))) [.inc 14,.get 14 14,.get 14 14]).index 14 = _
    rw [read]
    change (setI v₀ 14 (v₀.index (m+1))).index (v₀.index (m+1))=_
    rw [step,set_ne _ _ (by omega)]
    unfold v₀;rw [set_ne _ _ (by omega),set_ne _ _ (by omega),mid.same _ (by omega)]
  refine ⟨_,cv.seq ((straight sc u v routeFields).seq
    ((straight sc u w₀ routeStep).seq (straight sc u z routeTap))),
    mid.trans ⟨ay.vals,ay.field,ay.res,fun _ _=>ay.same _ (by omega)⟩,?_⟩
  rw [val,ay.same 15 (by decide),ay.same 16 (by decide),az.same 15 (by decide),
    az.same 16 (by decide),left,right,o]

#print axioms routeRun
end Bit
end PortEpoch.Physical.Reader
