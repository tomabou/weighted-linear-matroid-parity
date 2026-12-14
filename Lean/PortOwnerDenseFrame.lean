import PortOwnerDensePair

namespace PortOwnerView.Arm.DensePair
open Lean.Grind ParityCode ParityPrice ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Exit (Books)
open PortChart.Exit.Station (forgetKey)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (zeroCell priceAt rootCell masks mirror)
open PortGauge.Trim.Yard.Files.Repair (Ready)
open PortGauge.Reroll (control)
open PortEpoch.Physical.Reader.Clean (stripe Available)
open ForestLine.Executable (Desk)
open TensorBlocks (Table)
open PortFreshBank (top)
open PortRefresh (Plan)
open PortScanArena (limit mark)
open StencilPort (header)
set_option maxRecDepth 7800
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
variable {t : Table} {sc : Scalars P} {u : Input F P} {R k A B : Nat}
  {x y z : Ctrl F P} {s : FiveStore.Store F} {rr : PortRoster.Roster}
  {w : Books P} {d : Desk F P} {ms : Nat→Option Nat} {f past : Nat→Nat}

theorem Wrote.carrier (wr : Wrote x y (stripe u.n R+2*k) A B)
    (old : TrimCarrier t u R x s rr w d ms f past) (small : 2*k+1<physical u.n) :
    TrimCarrier t u R y s rr w d ms f past := by
  have hn:=Nat.lt_of_lt_of_le old.plan.space.legal.1 old.plan.space.legal.2
  have sp:=PortGauge.Trim.Yard.Files.space hn old.home.short R
  have lo:=sp.nonzero
  have hi:=sp.upper
  have ar:=old.plan.arena.above
  have enough:=old.plan.arena.safe
  have g:=PortScanArena.below t u
  have hh:=StencilPivotWindow.ceiling t
  have big:=Nat.mul_le_mul_left (physical u.n) lo
  rw [Nat.mul_comm (physical u.n) 64] at big
  have gap : vault u.n R+8*(physical u.n*physical u.n)≤limit u.n R := by
    have e:=sp.bounds
    have x:=Nat.mul_le_mul_left (physical u.n) (Nat.le_mul_of_pos_right (physical u.n)
      (FiveBound.width_pos (n:=u.n) hn))
    unfold limit PortScanGrow.capacity PortScanGrow.factor vault
    rw [Nat.mul_comm (FiveBound.width u.n) 1024,Nat.mul_left_comm (physical u.n) 1024,
      Nat.mul_left_comm (physical u.n) 1024]
    omega
  have low (i : Nat) (p : i<10 ∨ 48<i) (q : i<stripe u.n R) : y.index i=x.index i :=
    wr.keep i p (by omega) (by omega)
  have high (i : Nat) (p : stripe u.n R+physical u.n≤i) : y.index i=x.index i := by
    unfold stripe at p
    exact wr.keep i (by omega) (by unfold stripe;omega) (by unfold stripe;omega)
  have plan : Plan t u R y rr d := by
    apply old.plan.relocated
    · intro i e
      unfold top at ar
      exact low i (by omega) (by unfold stripe;omega)
    intro i e
    unfold PortDeadlineMerge.key
    rw [wr.values]
    exact old.plan.prices i e
  refine ⟨plan,StencilPivotWindow.keep old.live ?_ (fun i _=>congrFun wr.fields i),?_,
    ⟨(low _ (by unfold rootCell;omega) (by unfold rootCell stripe;omega)).trans old.reg.base,
      (low _ (by unfold rootCell;omega) (by unfold rootCell stripe;omega)).trans old.reg.endAt⟩,?_⟩
  · intro i e
    change i<7 ∨ i=9 ∨ header t≤i ∧ i<PortGauge.Deck.key t u.n ∨ x.index (header t+1)≤i at e
    change _ ∧ _ ∧ _ ∧ PortGauge.Deck.key t u.n≤top t u at g
    by_cases after : x.index (header t+1)≤i
    · exact high i (by unfold stripe;omega)
    exact low i (by omega) (by unfold stripe;omega)
  · intro i e
    exact (low _ (by unfold PortArm.Donor.bank mark;omega)
      (by unfold PortArm.Donor.bank mark stripe;omega)).trans (old.tags i e)
  apply PortGauge.Trim.Yard.Files.Repair.Rise.transfer old.home
  · intro i lo hi
    exact low i (by omega) (by unfold stripe;omega)
  · intro j mj i il
    have b:=(old.home.interval mj).2.2
    exact low _ (by omega) (by unfold stripe;omega)
  exact fun i _ _=>congrFun wr.values i

theorem Wrote.ready (wr : Wrote x y (stripe u.n R+2*k) A B)
    (old : Ready t u R x s rr w d ms f past) (small : 2*k+1<physical u.n) :
    Ready t u R y s rr w d ms f past := by
  let raw : TrimCarrier t u R x s rr w d ms f past :=
    ⟨old.plan,old.live,old.tags,old.reg,old.bank.toHome⟩
  have a:=wr.carrier raw small
  have hi:=old.bank.space.upper
  have lo:=old.bank.space.nonzero
  have big:=Nat.mul_le_mul_left (physical u.n) lo
  rw [Nat.mul_comm (physical u.n) 64] at big
  refine ⟨a.plan,a.live,a.tags,a.reg,a.home,old.bank.space,a.plan.dir,old.bank.link,
    old.bank.keys.move ?_⟩
  intro i low high
  unfold mirror at low
  exact wr.keep i (by omega) (by unfold stripe;omega) (by unfold stripe;omega)

#print axioms Wrote.ready
end PortOwnerView.Arm.DensePair
