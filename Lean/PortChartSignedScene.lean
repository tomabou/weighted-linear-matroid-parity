import PortChartSignedFireSpec
import PortChartSignedProjected

/-! Both ordinary and expanded frames hold unconditionally, including
when the last (or only) iteration was the cheap cap test. -/
namespace PortChart.Cutoff
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open ParityPrice (Lex)
open TensorBlocks (Table)
open StencilPort (header)
open PortWorld (Init Request zone clone series firstHeads reserve reserveFee Hit Link Padded)
open PortRecordBank (Trees)
open PortScanSort (levels)
open PortScanTariff (packet)
open PortLaneProofBill (orient)
open PortLaneProofDeadline (packed)
open PortWorldActual (task value warm config bill)
open PortWorldDeadline (SafeYard checkedOrder)
open PortLaneSceneDeadline (Saved)
open PortGauge.Trim.Yard (vault beforeVault gap fence)
open ForestLine.Executable (Desk)
open PortStrips (Shadow Parked)
open PortSignedCap (contactTime)
open PortClockShift (snapshot snapshotRun)
open PortRefresh (fetchRun fetchCost)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {price : Cmd}
  {prior : Request t price D x} {cap : Option (Lex P)} {u : Input F P} {sc : Scalars P}


structure Picked (prior : Request t price D x) (cap : Option (Lex P))
    (y : Ctrl F P) : Prop where
  status : y.index 103=(if (FiveScan.run (capped (task prior) cap)).winner.isSome then 2 else 1)
  found : ∀i, (FiveScan.run (capped (task prior) cap)).winner=some i →
      PortLaneWholeOutput.decoded y=orient (task prior) i ∧ y.field 1=FiveScan.lookup (task prior) i ∧
      PortIndexPacket.price y (y.index 101)=FiveScan.due (task prior) i ∧ 128≤y.index 101 ∧
      128≤y.index (y.index 101+2) ∧ 128≤y.index (y.index 101+3)

theorem headGuard (h : Init (2*D.N) prior y trees) (wide : 128≤header t)
    (old : Preloaded y cap) :
    ∃v,Runs D.sc D.u (contact t cap.isSome) y v
      ((8*D.N+7*(FiveScan.reads (capped (task prior) cap)+1))*packet t D.u.n) ∧
      Picked prior cap v ∧ PortScanArena.Protected t D.u (x.index 2) y v ∧
      (∀ j,128≤j → j<(zone prior).R → v.index j=y.index j) ∧
      (∀ j,16≤j → j<(zone prior).R → v.value j=y.value j) ∧
      v.index 87=y.index 87 ∧ SafeYard D.u.n (x.index 2) y v := by
  have card:=h.1.toPadded.card
  have ord : Ordered (series prior trees y) (task prior):=checkedOrder h
  obtain ⟨w,hot,p,inner⟩ := PortWorld.warmHeadsGap h
  have b := beforeVault (x.index 2) D.positive
    (show (PortWorld.queue prior).length≤2*D.N by have := h.1.toPadded.maxQueue.2;omega) card
  change clone prior+(PortWorld.queue prior).length*(8*levels D.N+4*levels D.N)+
    (series prior trees y).length*(4*levels D.N)+4*levels D.N≤vault D.u.n (x.index 2) at b
  rw [Nat.mul_add,Nat.mul_comm (series prior trees y).length] at b
  have bound := p.bound
  have lo : 128≤vault D.u.n (x.index 2) := by
    have size : 0<D.N := Nat.mul_pos (by decide : 0<64) D.positive
    unfold clone at b
    omega
  have inGap : Saved (vault D.u.n (x.index 2)) (config false h wide).scratch y w := by
    intro i lower upper
    exact inner i (by unfold PortWorld.Budget;omega) upper
  have room : w.index 60+4*(config false h wide).levels*(series prior trees y).length≤vault D.u.n (x.index 2) := by
    change w.index 60+4*levels D.N*_≤_
    omega
  have endpt : vault D.u.n (x.index 2)+16*(D.N*D.N) ≤ y.index 87 := by
    rw [h.2.1]
    have span := gap (x.index 2) D.positive
    have fx := (fence (x.index 2) D.positive).2.1
    unfold PortGauge.Trim.Yard.endBox at fx
    change vault D.u.n (x.index 2)+16*(PortBill.physical D.u.n*PortBill.physical D.u.n) ≤
      PortScanArena.limit D.u.n (x.index 2)-PortBill.physical D.u.n
    omega
  have sent := warm false h wide p card
  have expanded := warm true h wide p card

  have l₁ : 18≤(config false h wide).low:=Nat.le_trans (by decide) prior.geo.2.2.2
  have l₂ : 18≤(config true h wide).low:=Nat.le_trans (by decide) (PortWorld.headerLow prior)
  obtain ⟨v,trace,⟨spatial,_,floor,mid⟩,ans,lab⟩:=actual (sc:=D.sc) ord rfl
    (fun i m=>value i m) sent lo l₁ room inGap old
  obtain ⟨v',trace',⟨high,all,_,_⟩,_⟩:=actual (sc:=D.sc) ord rfl
    (fun i m=>value i m) expanded lo l₂ room inGap old
  have same := PortWorld.sameIndex trace trace'
  have price := PortStrips.sameValue trace trace'
  have pay := PortWorldActual.bill false h wide (FiveScan.reads (capped (task prior) cap))
  refine ⟨v,?_,⟨ans,lab⟩,spatial,fun k lo hi=>(congrFun same k).trans (all k lo hi),
    fun k lo hi=>(congrFun price k).trans (high.val k lo hi),floor,
    fun k lo hi => mid k lo (Nat.lt_of_lt_of_le hi endpt)⟩
  unfold contact
  refine (hot.seq trace).mono ?_
  let j := FiveScan.reads (capped (task prior) cap)+1
  have top : 18*j ≤ j*packet t D.u.n := by
    rw [Nat.mul_comm 18];exact Nat.mul_le_mul_left _ (by unfold packet;omega)
  change (PortLaneScene.budget (config false h wide)+2)*j+4≤6*j*packet t D.u.n at pay
  rw [Nat.add_mul (8*D.N)]
  simp only [Nat.add_mul (PortLaneScene.budget _)] at pay ⊢
  simp only [Nat.mul_assoc] at pay ⊢
  unfold j at *
  omega

#print axioms headGuard
end PortChart.Cutoff
