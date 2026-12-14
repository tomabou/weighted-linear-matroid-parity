import PortEpochDoorFinal
import PortEpochDoorRelease
/-! Read the parent, gate and tip of the falling blossom without scanning
the whole history. The two dereferences of a parent use its raw slot. -/
namespace PortEpoch.Physical.Reader
open Lean.Grind ParityCode ParityPrice ParityMachine
open PortChart hiding physical
open PortBill (physical)
open PeelArray (Block)
open PortChart.Exit (Harvest)
open ParityBud (ends)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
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

open PortOwnerView (AwakeView)
namespace Awake



open PortChart.Exit.Station (father)
open PortSeat (handle)


def readBoth : List Atom := [.get 17 17,.inc 17,.get 32 17,.inc 32,.get 32 32,.dec 32,.inc 17,.get 33 17]
def above := block [.mov 17 42] ;;ₚ hop 17 34 2 ;;ₚ block readBoth

theorem readBothRun (sc:Scalars P) (u:Input F P) (low:128≤T) (dir:Directory T N x d.s)
    (slotAt : x.index 17=slot T i) (fit:i<N)
    (prev : d.s.prev (d.s.g.block i)=some r) (sm:r<N) :
    ∃ y, Runs sc u (block readBoth) x y 8 ∧ Quiet x y 17 34 ∧
      y.index 32=r ∧ y.index 33=d.s.gate (d.s.g.block i) := by
  let a:=owner T N (d.s.g.block i)
  have he:128≤a:=by unfold a owner;omega
  have addr:x.index (x.index 17)=a:=by rw [slotAt,dir.slots.addr _ fit]
  let b:=setI (setI x 17 a) 17 (a+1)
  have p : b.index (a+1)=slot T r:=by
    unfold b;rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
    exact (dir.links.prev _ (dir.slots.bounded _ fit)).trans (by rw [prev,pointer])
  let c:=setI (setI b 32 (slot T r)) 32 (slot T r+1)
  have q:c.index (slot T r+1)=r+1:=by
    have h:128≤slot T r:=by unfold slot;omega
    unfold c b;repeat rw [set_ne _ _ (by omega)]
    exact dir.slots.name r sm
  let z:=setI (setI (setI c 32 (r+1)) 32 r) 17 (a+2)
  have g:z.index (a+2)=d.s.gate (d.s.g.block i):=by
    unfold z c b;repeat rw [set_ne _ _ (by omega)]
    exact dir.links.gate _ (dir.slots.bounded _ fit)
  have eq:after sc x readBoth=setI z 33 (z.index (a+2)):=by
    simp only [readBoth,after,act,addr,set_eq]
    rw [show (setI (setI x 17 a) 17 (a+1)).index (a+1)=_ from p]
    rw [show (setI (setI b 32 (slot T r)) 32 (slot T r+1)).index (slot T r+1)=_ from q]
    rfl
  refine ⟨_,straight sc u x readBoth,qblock sc x readBoth (by decide),?_⟩
  rw [eq]
  exact ⟨rfl,g⟩

theorem aboveRun (sc:Scalars P) (u:Input F P) (low:128≤T) (dir:Directory T N x d.s)
    (tag : x.index 42=T) (raw:x.index 34=i) (fit:i<N)
    (prev : d.s.prev (d.s.g.block i)=some r) (sm:r<N) :
    ∃y, Runs sc u above x y (5*N+11) ∧ Quiet x y 11 34 ∧
      y.index 32=r ∧ y.index 33=d.s.gate (d.s.g.block i) ∧
      y.index 13=x.index 13 ∧ y.index 14=x.index 14 := by
  let b:=setI x 17 (x.index 42)
  obtain ⟨z,h,a,e,f,sum,fix⟩:=shift sc u b 17 34 2 (by decide) (by decide) (by decide)
  have eq : z.index 17=slot T i:=by
    rw [sum,show b.index 17=T from tag,show b.index 34=i from raw,slot,Nat.mul_comm i 2]
  have same (j) (hi:j≠11 ∧ j≠17) : z.index j=x.index j:=
    (fix _ (by omega) (by omega)).trans (set_ne _ _ (by omega))
  obtain ⟨y,u₀,k,l,m⟩:=readBothRun sc u low (dir.copy fun _ l _=>same _ (by omega)) eq fit prev sm
  have first : Runs sc u (block [.mov 17 42]) x b 1:=straight sc u x _
  have old : Quiet x z 11 34:=⟨a,e,f,fun j t=>same _ (by omega)⟩
  refine ⟨y,(first.seq (h.seq u₀)).mono ?_,old.trans ⟨k.vals,k.field,k.res,fun _ _=>k.same _ (by omega)⟩,
    l,m,(k.same _ (by decide)).trans (same _ (by decide)),
    (k.same _ (by decide)).trans (same _ (by decide))⟩
  rw [show b.index 34=i from raw];omega

#print axioms aboveRun
end Awake
end Bit
end PortEpoch.Physical.Reader
