import PortOwnerRefresh
import BoardChroniclePhysicalSwitch
import PortDeepAwake
/-! Spilling the actual ten live release registers into the dedicated corridor does not change the controller plan or active-price registry. -/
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

namespace Machine

open PortGauge.Trim.Yard.Files (Home priceAt rootCell mirror Space)
open PortGauge.Trim.Yard.Files.Repair (Ready charged)
open PortGauge.Trim.Yard (roof)
open PortScanArena (limit)
open StencilPort (header)
open StencilPivotWindow (ceiling)
open FiveBound (width)
variable {f past : Nat→Nat} {s₀ : FiveStore.Store F} {r₀ : PortRoster.Roster}

open PortEpoch.Physical.Door (locker Parked)
structure Collar (x y : Ctrl F P) (R V N:Nat) : Prop where
  keep : ∀i,i<10 ∨ 49≤i → i<locker R N ∨ locker R N+10≤i → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem parkedCollar (h : Parked x y R N) : Collar x y R V N :=
  ⟨fun i m=>h.same i (by omega),h.field,h.value,h.result⟩

theorem raisedCollar (h : Untouched x y 10 42) : Collar x y R V N :=
  ⟨fun i m _=>h.same i (by omega),h.field,h.val,h.res⟩

theorem Collar.low (q : Collar x y R V N) (s : Space R V T N D) (i : Nat)
    (p : i<10 ∨ 49≤i) (l : i<index R N) : y.index i=x.index i := by
  have a:=s.upper
  have h:=s.nonzero
  exact q.keep _ p (by unfold locker;unfold index at *;omega)

theorem Collar.bank (q : Collar x y R V N) (s : Space R V T N D) (i : Nat)
    (l : V≤i) (_b : i<V+6*(N*N)) : y.index i=x.index i := by
  have a:=s.upper
  have h:=s.nonzero
  exact q.keep _ (by omega) (by unfold locker;omega)

theorem Collar.high (q : Collar x y R V N) (s : Space R V T N D) (i : Nat)
    (l : V+8*(N*N)≤i) : y.index i=x.index i := by
  have a:=s.upper
  have h:=s.nonzero
  exact q.keep _ (by omega) (by unfold locker;omega)

theorem Collar.home (q : Collar x y R V (physical n)) (s : Space R V T (physical n) D)
    (p : Home x n R V w f past) : Home y n R V w f past := by
  have z:=s.bounds
  refine charged p ⟨rfl,fun _ _=>⟨rfl,rfl⟩⟩ (fun i l h=>q.bank s i l (by omega)) ?_
  intro k m
  rw [PortGauge.Deck.value,q.val]
  exact (p.data k m).fee

theorem Collar.ready (q : Collar x y R (vault u.n R) (physical u.n))
    (a : Ready t u R x s₀ r₀ w d ds f past) : Ready t u R y s₀ r₀ w d ds f past := by
  have h:=a.bank.space
  have pos:=h.nonzero
  have high:=h.upper
  have size:=h.bounds
  have ar:=a.plan.arena
  have hi:=ar.safe
  have m:=ar.above
  have g:=PortScanArena.below t u
  have lo:=ceiling t
  have gap : vault u.n R + 8*(physical u.n*physical u.n) ≤ limit u.n R := by
    have k:=Nat.mul_le_mul_left (physical u.n) (Nat.le_mul_of_pos_right (physical u.n)
      (FiveBound.width_pos (n:=u.n) (by unfold physical at pos;omega)))
    unfold limit PortScanGrow.capacity PortScanGrow.factor vault
    rw [Nat.mul_comm (width u.n) 1024,Nat.mul_left_comm (physical u.n) 1024,Nat.mul_left_comm (physical u.n) 1024]
    omega
  have loc : PortRefresh.Plan t u R y r₀ d := by
    apply a.plan.relocated
    · intro i e
      unfold PortFreshBank.top at m
      exact q.low h _ (by omega) (by unfold index;omega)
    intro i e
    unfold PortDeadlineMerge.key
    rw [q.val]
    exact a.plan.prices _ e
  refine ⟨loc,StencilPivotWindow.keep a.live ?_ (fun i _=>congrFun q.field i),?_,
    ⟨(q.low h _ (by unfold rootCell;omega) (by unfold rootCell index;omega)).trans a.reg.base,
      (q.low h _ (by unfold rootCell;omega) (by unfold rootCell index;omega)).trans a.reg.endAt⟩,
    q.home h a.bank.toHome,h,loc.dir,a.bank.link,a.bank.keys.move ?_⟩
  · intro i e
    change i<7 ∨ i=9 ∨ header t≤i ∧ i<PortGauge.Deck.key t u.n ∨ x.index (header t+1)≤i at e
    change _ ∧ _ ∧ _ ∧ PortGauge.Deck.key t u.n≤PortFreshBank.top t u at g
    by_cases k : x.index (header t+1)≤i
    · exact q.high h _ (by omega)
    exact q.low h _ (by omega) (by unfold index;omega)
  · intro i b
    exact (q.low h _ (by unfold PortArm.Donor.bank PortScanArena.mark;omega)
      (by unfold PortArm.Donor.bank PortScanArena.mark index;omega)).trans (a.tags i b)
  intro i l hi
  exact q.bank h _ (by unfold mirror at l;omega) (by omega)

#print axioms Collar.ready
end Machine

end PortOwnerView


