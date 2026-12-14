import PortOwnerParcel
import BoardChroniclePhysicalSwitch

set_option linter.deprecated false
/-! The exact pre-paid deposit survives the Schur trigger, ten-register spill and post-inspection itinerary reversal. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart hiding physical
open PortChart.Replay (hop hopRun jumped Untouched)
open PortGauge.Trim.Yard (runUp runUpRun vault)
open PortGauge.Trim.Yard.Files (rootCell)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {z : Ctrl F P} {V H D C S M A B E L T n r : Nat}

namespace Arm

open BoardWalk (Legs)
open PeelArray (Block)
open PortArm (slot owner pointer Directory)
open PortArm.Donor (bank Tagged)
open ParityGuard (Role)
variable {xs : Legs} {g d₀ y₀ t₀ m o U J K Q W Y : Nat}

open PortChart.Exit.Reopen (bud tip)
variable {job : Page P}

open PortGauge.Trim.Yard.Files (Saved Home priceAt masks zeroCell)
open PortScanArena (mark)
open PortSeat (handle Hooks depot)
open PortChart.Exit.Reopen (headKey)
open PortChart.Exit.Station (forgetKey)
variable {p : Nat} {routes : Nat→List Nat} {owner₀ : Nat→Nat}

variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

open PortRefresh (Plan Prices)
open PortFreshBank (Space Stored)
open PortRoster (Encoded)
open PortClip (Live)
open PortSeat (Locked)
open StencilPort (header)
open PortScanArena (limit)
open PortGauge.Trim.Yard.Files.Repair.Rise (transfer)
variable {f past : Nat→Nat} {rr : PortRoster.Roster} {stock : List Nat} {st : FiveStore.Store F}
local notation "NN" => (physical u.n)
local notation "VV" => (vault u.n R)
local notation "DD" => ((VV)+8*((NN)*(NN)))


open PortEpoch.Physical.Door (Switched locker)
open PortEpoch.Physical.Schur (retireRoster)
variable (a₀ : Parcel t u R k x w d ds routes f past stock)
include a₀

theorem Parcel.stableAbove {i : Nat} (l : stable t u R i) :
    PortChart.archive t u.n≤i ∧ i<x.index (header t+1) ∧
    (i<locker R (NN) ∨ locker R (NN)+10≤i):=by
  have s:=PortFreshBank.before t u
  have h:=a₀.arena.safe
  have b:=ceiling R a₀.size.1
  unfold stable at l
  unfold locker
  omega

theorem Parcel.pulse (c : Switched t u R st x y v k rr) :
    Parcel t u R k y w d ds routes f past stock:=by
  obtain ⟨_,ar,sp,_,cash,_⟩:=c.ready
  refine a₀.move ar sp ?_ cash
  obtain ⟨z,p,q⟩:=c.via
  intro i b
  obtain ⟨a,e,zone⟩:=a₀.stableAbove b
  exact (q.safe (by unfold stable PortFreshBank.base physical at b;omega)).trans (p.fixed _ a e zone)

theorem Parcel.tall : 49≤(DD) ∧ (DD)+5*(NN)≤x.index (header t+1):=by
  obtain ⟨hn,pos,high,_,_,many⟩:=a₀.size
  have lim:=ceiling R hn
  have m:=a₀.arena.safe
  omega

theorem Parcel.turned (moves : Moves x y (DD) (NN)) (live : Live t u st x)
    (roster : Encoded t u rr x) :
    Parcel t u R k y w d ds routes f past stock ∧ Live t u st y ∧ Encoded t u rr y:=by
  obtain ⟨_,_,high,q,a,m⟩:=a₀.size
  have gap:=a₀.tall
  have gr:=a₀.arena.above
  have t0 : PortFreshBank.base t u≤PortFreshBank.top t u:=by unfold PortFreshBank.top;omega
  have low : ∀i,i<10 ∨ 49≤i→i≤PortFreshBank.top t u+1→y.index i=x.index i:=
    fun i hi l=>moves.keep _ (by omega) (.inl (by omega))
  have def₀:=PortFreshBank.before t u
  have def₁:=PortScanArena.below t u
  have ar : Arena t u R y:=by
    refine ⟨gr,?_,(low _ (by omega) (by omega)).trans a₀.arena.first,
      (low _ (by omega) (by omega)).trans a₀.arena.last⟩
    rw [low _ (by omega) (by omega)]
    exact a₀.arena.safe
  have sp : Space t u y:=by
    have v:=a₀.space
    refine ⟨⟨(low _ (by omega) (by omega)).trans v.dim,
      (low _ (by omega) (by omega)).trans v.pairs,v.small,?_⟩,
      (low _ (by omega) (by omega)).trans v.rank,?_,v.even,v.legal⟩
    · rw [low _ (by omega) (by omega)];exact v.room
    rw [low _ (by omega) (by omega)];exact v.high
  refine ⟨a₀.move ar sp ?_ moves.val,StencilPivotWindow.keep live ?_ (fun i _=>congrFun moves.field i),?_⟩
  · intro i w
    unfold stable at w
    exact moves.keep _ (by omega) (.inl (by omega))
  · intro i h
    change i<7 ∨ i=9 ∨ header t≤i ∧ i<PortScanArena.key t u.n ∨ x.index (header t+1)≤i at h
    exact moves.keep _ (by omega) (by omega)
  intro i hi
  have lo : 49≤extent t u:=by unfold extent positions queueBase PortChart.flags archive;omega
  rw [low _ (by omega) (by unfold PortFreshBank.top PortFreshBank.base physical;omega)]
  exact roster i hi

#print axioms Parcel.pulse
#print axioms Parcel.turned

end Arm

end PortOwnerView

