import BoardChronicleReleaseCollar
/-! The shadow price copy is mandatory on re-opening: old hidden arms had no guaranteed active height. Protect exactly the live Door outputs while issuing that copy. -/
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
open PortEpoch.Physical.Door (putAside pickUp putAsideRun pickUpRun perSide locker keepers)
open PortDeep (priced Exact freshenAwakeRun)
open PortShadow (Signed)
open PortChart.Exit (Station)
open Machine (parkedCollar raisedCollar)
variable {s : Frontline F P}
def prepare (t:Table) := (putAside t ;;ₚ PortDeep.transfer t true) ;;ₚ pickUp t
def restock (n:Nat) := (perSide n+(488*physical n+75))+perSide n

structure Primed (t:Table) (u:Input F P) (R k:Nat) (x y: Ctrl F P)
    (st:FiveStore.Store F) (rr:PortRoster.Roster) (w:Books P) (d:Desk F P)
    (ds:Nat→Option Nat) (routes:Nat→List Nat) (f past:Nat→Nat) (stock:List Nat)
    (s:Frontline F P) (sc:Scalars P) (h:Station sc u s w) : Prop where
  arrived : Ready t u R y st rr w (priced d w) ds f past
  stage : Parcel t u R k y w (priced d w) ds routes f past stock
  alias : AwakeView h.freshen.desk (priced d w) s.mark ds
  deep : Exact u.n R y h.freshen.desk w
  signed : Signed u.n R y h.freshen.desk w
  keep : ∀i∈keepers,y.index i=x.index i
  upper : ∀i,vault u.n R≤i→y.index i=x.index i
  money : ∀i, i<queueBase t u ∨ queueBase t u+2*physical u.n≤i → y.value i=x.value i
  result : y.result=x.result
  low : ∀j,49≤j→j<R+298*physical u.n+4→y.index j=x.index j

variable {h:Station sc u s w}
theorem Primed.stated (r₀:Primed t u R k x y st rr w d ds routes f past stock s sc h)
    (c:Stated x (DD) r g t₀ j xs) : Stated y (DD) r g t₀ j xs :=
  ⟨(r₀.keep _ (by decide)).trans c.left,(r₀.keep _ (by decide)).trans c.right,
    (r₀.keep _ (by decide)).trans c.stem,(r₀.keep _ (by decide)).trans c.gate,
    (r₀.keep _ (by decide)).trans c.tip,(r₀.keep _ (by decide)).trans c.mate,
    c.source.copy (fun i a _=>r₀.upper i (by omega))⟩

theorem prepareRun (h:Station sc u s w)
    (wide : 128≤header t) (p₀:Ready t u R x st rr w d ds f past)
    (old:Parcel t u R k x w d ds routes f past stock)
    (e₀:AwakeView s.desk d s.mark ds)
    (deep:Exact u.n R x s.desk w) (signed:Signed u.n R x s.desk w) :
    ∃y,Runs sc u (prepare t) x y (restock u.n) ∧
      Primed t u R k x y st rr w d ds routes f past stock s sc h:=by
  obtain ⟨a₀,left,c⟩:=putAsideRun sc old.space old.arena p₀.plan.size
  have p₁:=(parkedCollar c).ready p₀
  have deep₁ : Exact u.n R a₀ s.desk w:=by
    intro i hi
    unfold PortDeadlineMerge.key
    rw [c.value]
    exact deep i hi
  have sign₁ : Signed u.n R a₀ s.desk w:=by
    intro i hi
    unfold PortDeadlineMerge.key
    rw [c.value]
    exact signed i hi
  obtain ⟨z,go,spill,active,view,d₂,sign₂⟩:=freshenAwakeRun h p₁ wide e₀ deep₁ sign₁
  unfold PortDeep.Spill at spill
  obtain ⟨_,n,rise,base,low,_⟩:=old.size
  have restored : PortEpoch.Physical.Door.Saved x z (locker R (NN)) keepers:=by
    intro i hi
    exact (spill.ix _ (by unfold locker;omega)).trans (c.stash i hi)
  obtain ⟨y,tail,a,held⟩:=pickUpRun sc active.plan.space active.plan.arena active.plan.size restored
  have seen:=(raisedCollar a).ready active
  have carried (i:Nat) (b:49≤i)
      (lim:i<R+298*(NN)+4 ∨ R+298*(NN)+14≤i) : y.index i=x.index i:=
    (a.same i (by omega)).trans ((spill.ix _ (by omega)).trans
      (c.same _ (by omega) (by unfold locker;omega)))
  refine ⟨y,(left.seq go).seq tail,seen,old.reprice seen
    (fun i a=>carried _ (Nat.le_trans low a.1) a.2.2),view,?_,?_,held,
    fun i b=>carried _ (by omega) (by omega),
    fun i b=>(congrFun a.val _).trans ((spill.val i b).trans (congrFun c.value _)),
    a.res.trans (spill.res.trans c.result),fun _ a h=>carried _ a (Or.inl h)⟩
  · intro i hi
    unfold PortDeadlineMerge.key
    rw [a.val]
    exact d₂ i hi
  intro i hi
  unfold PortDeadlineMerge.key
  rw [a.val]
  exact sign₂ i hi

#print axioms prepareRun

end Arm

end PortOwnerView


