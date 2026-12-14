import BoardChroniclePorter
import PortOwnerFrame
import PortChartGaugeDropPaid
import PortChartGaugeForgeReady

/-! Delete a signed cut's literal four-word registry row without first
asking the old raw owner mirror to describe the newly reheaded desk.
The subsequent linear Forge pass rebuilds that mirror. -/
namespace PortOwnerView.Arm
open Lean.Grind ParityCode ParityPrice ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Exit (Books Network)
open PortChart.Exit.Station (forgetKey)
open PortGauge.Trim.Yard (vault roof)
open PortGauge.Trim.Yard.Files (Home priceAt rootCell zeroCell)
open PortGauge.Trim.Yard.Files.Repair (Registry Safe Ready)
open PortGauge.Trim.Yard.Files.Repair.Remove (without)
open PortFreshBank (top)
open PortRefresh (Plan)
open PortArm.Donor (Tagged)
open PortClip (Live)
open ForestLine.Executable (Desk)
open TensorBlocks (Table)
open StencilPort (header)
open StencilPivotWindow (ceiling)
open PortScanArena (limit mark)
open FiveBound (width)
open PortEpoch.Physical.Door (locker Parked)
open PortChart.Replay (Untouched)
open PortGauge.Trim.Yard.Files (Space mirror)
open PortGauge.Trim.Yard.Files.Repair (charged)
set_option maxRecDepth 7800
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
variable {t : Table} {sc : Scalars P} {u : Input F P} {R k : Nat}
  {x y z : Ctrl F P} {s : FiveStore.Store F} {rr : PortRoster.Roster}
  {w : Books P} {d : Desk F P} {ms : Nat→Option Nat} {f past : Nat→Nat}

section LowFrame
variable {V N n T D : Nat}
structure TrimFrame (x y : Ctrl F P) (R V N:Nat) : Prop where
  keep : ∀i,i<10 ∨ 49≤i → i<locker R N ∨ locker R N+10≤i → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem parkedTrimFrame (h : Parked x y R N) : TrimFrame x y R V N :=
  ⟨fun i m=>h.same i (by omega),h.field,h.value,h.result⟩

theorem raisedTrimFrame (h : Untouched x y 10 42) : TrimFrame x y R V N :=
  ⟨fun i m _=>h.same i (by omega),h.field,h.val,h.res⟩

theorem TrimFrame.low (q : TrimFrame x y R V N) (s : Space R V T N D) (i : Nat)
    (p : i<10 ∨ 49≤i) (l : i<index R N) : y.index i=x.index i := by
  have a:=s.upper
  have h:=s.nonzero
  exact q.keep _ p (by unfold locker;unfold PortOwnerView.index at *;omega)

theorem TrimFrame.bank (q : TrimFrame x y R V N) (s : Space R V T N D) (i : Nat)
    (l : V≤i) (_b : i<V+6*(N*N)) : y.index i=x.index i := by
  have a:=s.upper
  have h:=s.nonzero
  exact q.keep _ (by omega) (by unfold locker;omega)

theorem TrimFrame.high (q : TrimFrame x y R V N) (s : Space R V T N D) (i : Nat)
    (l : V+8*(N*N)≤i) : y.index i=x.index i := by
  have a:=s.upper
  have h:=s.nonzero
  exact q.keep _ (by omega) (by unfold locker;omega)

theorem TrimFrame.home (q : TrimFrame x y R V (physical n)) (s : Space R V T (physical n) D)
    (p : Home x n R V w f past) : Home y n R V w f past := by
  have z:=s.bounds
  refine charged p ⟨rfl,fun _ _=>⟨rfl,rfl⟩⟩ (fun i l h=>q.bank s i l (by omega)) ?_
  intro k m
  rw [PortGauge.Deck.value,q.val]
  exact (p.data k m).fee

end LowFrame

structure TrimCarrier (t : Table) (u : Input F P) (R : Nat) (x : Ctrl F P)
    (s : FiveStore.Store F) (rr : PortRoster.Roster) (w : Books P) (d : Desk F P)
    (ms : Nat→Option Nat) (f past : Nat→Nat) : Prop where
  plan : Plan t u R x rr d
  live : Live t u s x
  tags : Tagged (mark u.n R) (physical u.n) x ms
  reg : Registry x (physical u.n) R (vault u.n R) w.cs.length
  home : Home x u.n R (vault u.n R) w f past

theorem TrimCarrier.parked (a : TrimCarrier t u R x s rr w d ms f past)
    (b : TrimFrame x y R (vault u.n R) (physical u.n)) :
    TrimCarrier t u R y s rr w d ms f past := by
  have hn:=Nat.lt_of_lt_of_le a.plan.space.legal.1 a.plan.space.legal.2
  have h:=PortGauge.Trim.Yard.Files.space hn a.home.short R
  have pos:=h.nonzero
  have high:=h.upper
  have ar:=a.plan.arena
  have hi:=ar.safe
  have m:=ar.above
  have g:=PortScanArena.below t u
  have lo:=ceiling t
  have gap : vault u.n R+8*(physical u.n*physical u.n)≤limit u.n R := by
    have p:=Nat.mul_le_mul_left (physical u.n) (Nat.le_mul_of_pos_right (physical u.n)
      (FiveBound.width_pos (n:=u.n) (by unfold physical at pos;omega)))
    unfold limit PortScanGrow.capacity PortScanGrow.factor vault
    rw [Nat.mul_comm (width u.n) 1024,Nat.mul_left_comm (physical u.n) 1024,Nat.mul_left_comm (physical u.n) 1024]
    omega
  have plan : Plan t u R y rr d := by
    apply a.plan.relocated
    · intro i e
      unfold top at m
      exact b.low h _ (by omega) (by unfold PortOwnerView.index;omega)
    intro i e
    unfold PortDeadlineMerge.key
    rw [b.val]
    exact a.plan.prices _ e
  refine ⟨plan,StencilPivotWindow.keep a.live ?_ (fun i _=>congrFun b.field i),?_,
    ⟨(b.low h _ (by unfold rootCell;omega) (by unfold rootCell PortOwnerView.index;omega)).trans a.reg.base,
      (b.low h _ (by unfold rootCell;omega) (by unfold rootCell PortOwnerView.index;omega)).trans a.reg.endAt⟩,
    b.home h a.home⟩
  · intro i e
    change i<7 ∨ i=9 ∨ header t≤i ∧ i<PortGauge.Deck.key t u.n ∨ x.index (header t+1)≤i at e
    change _ ∧ _ ∧ _ ∧ PortGauge.Deck.key t u.n≤top t u at g
    by_cases k : x.index (header t+1)≤i
    · exact b.high h _ (by omega)
    exact b.low h _ (by omega) (by unfold PortOwnerView.index;omega)
  intro i j
  exact (b.low h _ (by unfold PortArm.Donor.bank mark;omega)
    (by unfold PortArm.Donor.bank mark PortOwnerView.index;omega)).trans (a.tags i j)

theorem TrimFrame.ready (b : TrimFrame x y R (vault u.n R) (physical u.n))
    (a : Ready t u R x s rr w d ms f past) : Ready t u R y s rr w d ms f past := by
  let old : TrimCarrier t u R x s rr w d ms f past :=
    ⟨a.plan,a.live,a.tags,a.reg,a.bank.toHome⟩
  have q := old.parked b
  have wide:=Nat.mul_le_mul_left (physical u.n) a.bank.space.nonzero
  rw [Nat.mul_comm (physical u.n) 64] at wide
  exact ⟨q.plan,q.live,q.tags,q.reg,q.home,a.bank.space,q.plan.dir,a.bank.link,
    a.bank.keys.move (fun i lo hi=>b.bank a.bank.space i (by unfold mirror at lo;omega) (by omega))⟩

theorem TrimCarrier.delete (sc : Scalars P) (a : TrimCarrier t u R x s rr w d ms f past)
    (mk : k∈w.cs) (ptr : x.index (zeroCell R (physical u.n))=priceAt (vault u.n R) f k) :
    ∃ y,Runs sc u (PortGauge.Trim.Yard.Files.Repair.Remove.cmd t) x y (1100*physical u.n) ∧
      Safe x y R (vault u.n R) (physical u.n) ∧
      TrimCarrier t u R y s rr (forgetKey w k) d ms f past := by
  have hn:=Nat.lt_of_lt_of_le a.plan.space.legal.1 a.plan.space.legal.2
  have sp:=PortGauge.Trim.Yard.Files.space hn a.home.short R
  obtain ⟨_,_,q⟩ := PortGauge.Trim.Yard.Files.Repair.Remove.cut a.home.distinct mk
  obtain ⟨y,run,e⟩ := PortGauge.Trim.Yard.Files.Repair.Remove.run sc a.plan.space a.plan.arena a.plan.size
    a.reg sp a.home ptr q
  obtain ⟨small,len⟩ := q.small a.home
  have fr := e.safe sp.nonzero small
  refine ⟨y,run,fr,fr.plan sp a.plan,fr.live sp a.plan.arena a.live,fr.tags sp a.tags,?_,q.home a.home sp e⟩
  refine ⟨(e.keep _ (by unfold rootCell;omega) (by unfold rootCell;omega)
    (by have := sp.upper;unfold rootCell;omega)).trans a.reg.base,?_⟩
  change y.index (rootCell R (physical u.n)+1)=vault u.n R+8*physical u.n+4*(without w k).cs.length
  rw [e.endAt,len]
  omega

#print axioms TrimCarrier.parked
#print axioms TrimCarrier.delete
end PortOwnerView.Arm
