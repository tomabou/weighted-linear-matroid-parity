import PortOwnerDeparture
/-! Re-index the surviving parcel when shadow prices are refreshed but the old seat and slot names are fixed. -/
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

theorem Parcel.reprice (a₀ : Parcel t u R k x w d ds routes f past stock)
    (act : Ready t u R y st rr w d₁ ds f past)
    (rel : ∀i,stable t u R i→y.index i=x.index i) :
    Parcel t u R k y w d₁ ds routes f past stock:=by
  obtain ⟨_,n,h,q,a,m⟩:=a₀.size
  have lo (i : Nat) (l:PortFreshBank.base t u≤i) (hi:i<R+298*(NN)+4) : y.index i=x.index i:=
    rel _ ⟨l,by omega,.inl hi⟩
  have up (i : Nat) (l:(VV)≤i) (hi:i<(DD)) : y.index i=x.index i:=
    rel _ ⟨by omega,hi,.inr (by omega)⟩
  have zone (i : Nat) (e:Fence (NN) R (VV) i) : y.index i=x.index i:=by
    unfold Fence index at e
    exact rel _ (by unfold stable;omega)
  have c:=act.plan
  refine ⟨c.arena,c.space,c.dir,act.tags,c.words,c.prices,c.bound,
    a₀.stored.keep ?_,(lo _ (by unfold zeroCell;omega) (by unfold zeroCell;omega)).trans a₀.ticket,
    act.reg,act.bank.toHome,a₀.links,a₀.buds,a₀.locked.transfer a₀.buds ?_ ?_,
    a₀.floor.keep a₀.links zone,
    a₀.cached.keep (by omega) (fun _ b=>a₀.links _ (List.mem_of_mem_erase b)) zone⟩
  · intro i l hi
    have u:=a₀.arena.above
    exact lo _ l (by omega)
  · intro i l r
    unfold handle at l r
    exact up _ (by omega) (by omega)
  intro i l r
  unfold depot at l r
  exact up _ (by omega) (by omega)

#print axioms Parcel.reprice

end Arm

end PortOwnerView

