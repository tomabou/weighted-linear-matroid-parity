import PortChartGaugeYardFence
import PortWorldActualDeadline
import PortLaneProofDeadlineGap
import PortWorldRunGap

/-! Clone/stack gap invariant for the unmodified machine. -/
namespace PortWorldDeadline
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open TensorBlocks (Table)
open StencilPort (header)
open PortWorld (Init)
open PortWorld (zone clone Full rowsAt restTree published series firstHeads)
open PortRecordBank (Trees)
open PortScanSort (levels)
open PortScanTariff (packet)
open RollKernel (Recipe)
open PortLaneProofBill (orient)
open PortLaneProofDeadline (packed)
open PortWorldActual (task value contact warm config bill)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {price : Cmd}
  {prior : PortWorld.Request t price D x}


open PortLaneSceneDeadline (Saved)
open PortGauge.Trim.Yard (vault beforeVault gap fence)

def SafeYard (n R : Nat) (x y : Ctrl F P) : Prop :=
  Saved (vault n R) (vault n R+16*(PortBill.physical n*PortBill.physical n)) x y

theorem SafeYard.trans {n R : Nat} (a : SafeYard n R x y) (b : SafeYard n R y z) :
    SafeYard n R x z := by
  intro i l r
  exact ⟨(b i l r).1.trans (a i l r).1,(b i l r).2.trans (a i l r).2⟩

theorem firstGap (h : Init (2*D.N) prior y trees) (wide : 128≤header t)
    (card : (series prior trees y).length≤D.N*D.N)
    (order : (series prior trees y).map PortWorld.erase=(FiveScan.order (task prior)).map (packed (task prior))) :
    ∃ v, Runs D.sc D.u (contact t) y v
      ((8*D.N+6*(FiveScan.reads (task prior)+1))*packet t D.u.n) ∧
      v.index 103=(if (FiveScan.run (task prior)).winner.isSome then 2 else 1) ∧
      ∀ i, (FiveScan.run (task prior)).winner=some i →
        PortLaneWholeOutput.decoded v=orient (task prior) i ∧ v.field 1=FiveScan.lookup (task prior) i ∧
        PortIndexPacket.price v (v.index 101)=FiveScan.due (task prior) i ∧ 128≤v.index 101 ∧
        128≤v.index (v.index 101+2) ∧ 128≤v.index (v.index 101+3) ∧
        PortScanArena.Protected t D.u (x.index 2) y v ∧
        (∀ j,128≤j → j<(zone prior).R → v.index j=y.index j) ∧ v.index 87=y.index 87 ∧
        SafeYard D.u.n (x.index 2) y v := by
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
  obtain ⟨v,trace,ans,lab⟩ := PortLaneProofDeadline.byProjectedGap (sc:=D.sc)
    (config false h wide) (task prior) (series prior trees y) order (fun i m=>value i m) sent lo room inGap
  obtain ⟨v',trace',_,lab'⟩ := PortLaneProofDeadline.byProjected (sc:=D.sc)
    (config true h wide) (task prior) (series prior trees y) order (fun i m=>value i m) expanded
  have same := PortWorld.sameIndex trace trace'
  have pay := bill false h wide (FiveScan.reads (task prior))
  refine ⟨v,?_,ans,?_⟩
  rotate_left
  · intro i win
    obtain ⟨a,b,c,d,e,f,g,_,j,mid⟩ := lab i win
    obtain ⟨_,_,_,_,_,_,_,all,_⟩ := lab' i win
    exact ⟨a,b,c,d,e,f,g,fun k lo hi=>(congrFun same k).trans (all k lo hi),j,
      fun k lo hi => mid k lo (Nat.lt_of_lt_of_le hi endpt)⟩
  unfold contact
  refine (hot.seq trace).mono ?_
  rw [Nat.add_mul (8*D.N)]
  omega

theorem actualGap (h : Init (2*D.N) prior y trees) (wide : 128≤header t) :
    ∃ v, Runs D.sc D.u (contact t) y v
      ((8*D.N+6*(FiveScan.reads (task prior)+1))*packet t D.u.n) ∧
      v.index 103=(if (FiveScan.run (task prior)).winner.isSome then 2 else 1) ∧
      ∀ i, (FiveScan.run (task prior)).winner=some i →
        PortLaneWholeOutput.decoded v=orient (task prior) i ∧ v.field 1=FiveScan.lookup (task prior) i ∧
        PortIndexPacket.price v (v.index 101)=FiveScan.due (task prior) i ∧ 128≤v.index 101 ∧
        128≤v.index (v.index 101+2) ∧ 128≤v.index (v.index 101+3) ∧
        PortScanArena.Protected t D.u (x.index 2) y v ∧
        (∀ j,128≤j → j<(zone prior).R → v.index j=y.index j) ∧ v.index 87=y.index 87 ∧
        SafeYard D.u.n (x.index 2) y v :=
  firstGap h wide h.1.toPadded.card (checkedOrder h)


#print axioms SafeYard.trans
#print axioms firstGap
#print axioms actualGap

end PortWorldDeadline
