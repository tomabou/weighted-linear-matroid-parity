import PortOwnerBounds

set_option linter.deprecated false
/-! Separate the non-roster, non-matrix source material from the two slots actually consumed on one paid signed release. -/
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


def stable (t : Table) (u : Input F P) (R i : Nat) :=
  PortFreshBank.base t u≤i ∧ i<vault u.n R+8*(physical u.n*physical u.n) ∧
   (i<R+298*physical u.n+4 ∨ R+298*physical u.n+14≤i)

structure Parcel (t : Table) (u : Input F P) (R k : Nat) (x : Ctrl F P)
    (w : Books P) (d : Desk F P) (ds : Nat→Option Nat) (routes : Nat→List Nat)
    (f past : Nat→Nat) (stock : List Nat) : Prop where
  arena : Arena t u R x
  space : Space t u x
  dir : Directory (mark u.n R) (physical u.n) x d.s
  tags : Tagged (mark u.n R) (physical u.n) x ds
  roles : PortRole.Words u.n R x d
  prices : Prices t u x d
  bound : ∀i∈d.shelf.axes,i<physical u.n
  stored : Stored t u x stock
  ticket : x.index (zeroCell R (physical u.n))=priceAt (vault u.n R) f k
  reg : Registry x (physical u.n) R (vault u.n R) w.cs.length
  home : Home x u.n R (vault u.n R) w f past
  links : ∀j∈w.cs,(w.link j).1<physical u.n
  buds : ∀j∈w.cs,bud w j<physical u.n
  locked : Locked x u.n R w routes
  floor : Floor x (physical u.n) R (vault u.n R) w
  cached : Cached x (physical u.n) R (vault u.n R) (forgetKey w k)

theorem ceiling (R : Nat) (hn : 0<n) :
    vault n R+16*(physical n*physical n)≤limit n R:=by
  have f:=PortGauge.Trim.Yard.fence R hn
  have g:=PortGauge.Trim.Yard.gap R hn
  unfold PortGauge.Trim.Yard.endBox at f
  omega

variable (a₀ : Parcel t u R k x w d ds routes f past stock)
include a₀

theorem Parcel.size : 0<u.n ∧ 64≤(NN) ∧ R+312*(NN)≤(VV) ∧
    PortFreshBank.base t u≤R ∧ 49≤PortFreshBank.base t u ∧ 64*(NN)≤(NN)*(NN) := by
  have h:=a₀.space.legal
  have hn : 0<u.n:=by omega
  have q:=(PortGauge.Trim.Yard.Files.space (d:=0) hn (Nat.zero_le _) R).upper
  have a:=a₀.arena.above
  have b:=PortFreshBank.before t u
  have w₀ : 64≤(NN):=by unfold physical;omega
  unfold PortFreshBank.top at a
  exact ⟨hn,w₀,by omega,by omega,by omega,Nat.mul_le_mul_right _ w₀⟩

theorem Parcel.move (ar : Arena t u R y) (sp : Space t u y)
    (rel : ∀i,stable t u R i→y.index i=x.index i) (money : y.value=x.value) :
    Parcel t u R k y w d ds routes f past stock:=by
  obtain ⟨_,n,h,q,a,m⟩:=a₀.size
  have lo (i : Nat) (l:PortFreshBank.base t u≤i) (hi:i<R+298*(NN)+4) : y.index i=x.index i:=
    rel _ ⟨l,by omega,.inl hi⟩
  have up (i : Nat) (l:(VV)≤i) (hi:i<(DD)) : y.index i=x.index i:=
    rel _ ⟨by omega,hi,.inr (by omega)⟩
  have zone (i : Nat) (e:Fence (NN) R (VV) i) : y.index i=x.index i:=by
    unfold Fence index at e
    exact rel _ (by unfold stable;omega)
  refine ⟨ar,sp,a₀.dir.copy ?_,?_,a₀.roles.copy ?_ a₀.bound,?_,a₀.bound,
    a₀.stored.keep ?_,(lo _ (by unfold zeroCell;omega) (by unfold zeroCell;omega)).trans a₀.ticket,
    ⟨(lo _ (by unfold rootCell;omega) (by unfold rootCell;omega)).trans a₀.reg.base,
     (lo _ (by unfold rootCell;omega) (by unfold rootCell;omega)).trans a₀.reg.endAt⟩,
    transfer a₀.home (fun i r s=>up i r (by omega)) ?_ (fun i _ _=>congrFun money i),
    a₀.links,a₀.buds,a₀.locked.transfer a₀.buds ?_ ?_,
    a₀.floor.keep a₀.links zone,
    a₀.cached.keep (by omega) (fun _ b=>a₀.links _ (List.mem_of_mem_erase b)) zone⟩
  · intro i l w₀
    unfold PortArm.limit mark at w₀
    unfold mark at l
    exact lo _ (by omega) (by omega)
  · intro i l
    rw [lo _ (by unfold bank mark;omega) (by unfold bank mark;omega),a₀.tags i l]
  · intro i l hi
    unfold PortRole.bank at l hi
    exact lo _ (by omega) (by omega)
  · intro i l
    unfold PortDeadlineMerge.key
    rw [money]
    exact a₀.prices i l
  · intro i l hi
    have u:=a₀.arena.above
    exact lo _ l (by omega)
  · intro j mj i hi
    have bound:=Nat.mul_le_mul_left (NN) (Nat.le_of_lt (a₀.home.inside _ mj))
    exact up _ (by unfold masks;omega) (by unfold masks;omega)
  · intro i l r
    unfold handle at l r
    exact up _ (by omega) (by omega)
  intro i l r
  unfold depot at l r
  exact up _ (by omega) (by omega)

#print axioms Parcel.move

end Arm

end PortOwnerView

