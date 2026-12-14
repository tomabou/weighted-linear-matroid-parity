import PortOwnerParcel
import BoardChronicleHandoff
import BoardChronicleTiles

set_option linter.deprecated false
/-! Pop exactly one exposed row from the winning descriptor. The released owner's old disclosure remains available for the door query until the reheader. -/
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


open PortGauge.Trim.Yard.Files.Repair (Ready)
open PortChart.Exit (RoundState Station Pocket)
open PortChart.Exit.Reopen (Top Shell)
open BoardCalendar (Log)
variable {g₁ : Shelf F} {sl : Frontline F P} {storage : Nat→Nat→List Nat} {δ : Lex P}
    {l₀ : Log F P} {result : Pocket F P}
    {phase : RoundState sc u sl w routes storage}
local notation "Next" => (w.tick sl.desk sl.mark δ)

theorem load (sc : Scalars P) (active : Ready t u R x st rr w d ds f past)
    (cache : Cached x (NN) R (VV) w)
    (hooks : Locked x u.n R w routes) (fuel : Stored t u x stock)
    (geo : Shell u d.shelf w) (shell : Shell u g₁ (forgetKey w k)) (top : Top w k)
    (ptr : x.index (zeroCell R (NN))=priceAt (VV) f k) :
    ∃y,Runs sc u (Machine.release t) x y (1328*(NN)) ∧
      Machine.Posted t u R x y st rr w (forgetKey w k) d ds f past ∧
      Parcel t u R k y w d ds routes f past stock:=by
  have old:=active.plan
  have bound i (m:i∈w.cs):=old.bound _ (geo.budAxis m)
  have support:=active.bank.space
  have n:=support.nonzero
  have m:=Nat.mul_le_mul_right (NN) n
  have hi:=active.plan.arena.above
  have lo:=PortFreshBank.before t u
  obtain ⟨y,c,cap,floor,now⟩:=Machine.releaseWithFloor sc active cache geo shell top
    ((List.reverse_perm _).nodup_iff.mp active.bank.distinct) ptr
  have a:=cap.ready
  have p:=a.plan
  refine ⟨y,c,cap,p.arena,p.space,p.dir,a.tags,p.words,p.prices,p.bound,
    fuel.keep ?_,now,a.reg,a.bank.toHome,a.bank.link,bound,hooks.transfer bound ?_ ?_,floor,cap.cached⟩
  · intro i b u
    exact cap.low support _ (by omega) (by unfold index;omega)
  · intro i b u
    unfold handle at b u
    exact cap.bank support _ (by omega) (by omega)
  intro i b u
  unfold depot at b u
  exact cap.bank support _ (by omega) (by omega)

theorem depart (old : RoundState.Release phase l₀ δ i j k result)
    (event : RoundState.Trigger phase δ) (same:l₀.desk=sl.desk)
    (active : Ready t u R x st rr (Next) d ds f past)
    (desk : d.shelf=sl.desk.shelf)
    (cache : Cached x (NN) R (VV) w)
    (hooks : Locked x u.n R w routes) (fuel : Stored t u x stock)
    (ptr : x.index (zeroCell R (NN))=priceAt (VV) f k) :
    ∃y,Runs sc u (Machine.release t) x y (1328*(NN)) ∧
      Machine.Posted t u R x y st rr (Next) (forgetKey (Next) k) d ds f past ∧
      Parcel t u R k y (Next) d ds routes f past stock:=by
  have stat:=phase.mounted.st
  have c:=phase.mounted.stock
  have mk:=old.mature.1
  have pay:=old.mature.2.1
  let next:=stat.advance event.closed event.timed event.pos
  obtain ⟨_,_,clean,cal⟩:=stat.paidRefresh same c.cab c.vault c.prior
    event.closed event.timed event.pos mk pay old.mature.2.2
  have top₀:=(stat.paidStock next c).cab.top
  have geo : Shell u sl.desk.shelf (Next):=
    ⟨next.armed.ready.table,next.escrow.layout,top₀,next.escrow.own,next.escrow.real⟩
  have top : Top (Next) k:=fallingTop (a:=(sl.shift δ).desk) geo next.escrow.toNetwork mk pay
  have shell:=next.refreshed.shellAfter (q:=PortChart.Exit.Chronicle.tileRequest u sl w routes storage k)
    (pool:=PortChart.Exit.Station.splitPool u w k routes) (xs:=[]) (p:=0) mk clean cal top₀
  exact load sc active (cache.rebook rfl rfl rfl) ⟨hooks.content,hooks.holds⟩ fuel (by rw [desk];exact geo) shell top ptr

#print axioms depart

end Arm

end PortOwnerView

