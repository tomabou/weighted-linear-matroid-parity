import PortWorldDeterminism
import PortWorldActualWarm
import PortWorldSeries
import PortLaneProofDeadline
import PortWorldActualFirst

/-! Initial stable scan, including real cold-to-hot assembly, literal
controller relocation and recovery of the exact winning ordered pair. -/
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

theorem first (h : Init (2*D.N) prior y trees) (wide : 128≤header t)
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
        (∀ j,128≤j → j<(zone prior).R → v.index j=y.index j) ∧ v.index 87=y.index 87 := by
  obtain ⟨w,hot,p⟩ := PortWorld.warmHeads h
  have sent := warm false h wide p card
  have expanded := warm true h wide p card
  obtain ⟨v,trace,ans,lab⟩ := PortLaneProofDeadline.byProjected (sc:=D.sc)
    (config false h wide) (task prior) (series prior trees y) order (fun i m=>value i m) sent
  obtain ⟨v',trace',_,lab'⟩ := PortLaneProofDeadline.byProjected (sc:=D.sc)
    (config true h wide) (task prior) (series prior trees y) order (fun i m=>value i m) expanded
  have same := PortWorld.sameIndex trace trace'
  have pay := bill false h wide (FiveScan.reads (task prior))
  refine ⟨v,?_,ans,?_⟩
  rotate_left
  · intro i win
    obtain ⟨a,b,c,d,e,f,g,_,j⟩ := lab i win
    obtain ⟨_,_,_,_,_,_,_,all,_⟩ := lab' i win
    exact ⟨a,b,c,d,e,f,g,fun k lo hi=>(congrFun same k).trans (all k lo hi),j⟩
  unfold contact
  refine (hot.seq trace).mono ?_
  rw [Nat.add_mul (8*D.N)]
  omega

theorem checkedOrder (h : Init (2*D.N) prior y trees) :
    (series prior trees y).map PortWorld.erase=(FiveScan.order (task prior)).map (packed (task prior)) :=
  h.1.toPadded.projected

theorem actual (h : Init (2*D.N) prior y trees) (wide : 128≤header t) :
    ∃ v, Runs D.sc D.u (contact t) y v
      ((8*D.N+6*(FiveScan.reads (task prior)+1))*packet t D.u.n) ∧
      v.index 103=(if (FiveScan.run (task prior)).winner.isSome then 2 else 1) ∧
      ∀ i, (FiveScan.run (task prior)).winner=some i →
        PortLaneWholeOutput.decoded v=orient (task prior) i ∧ v.field 1=FiveScan.lookup (task prior) i ∧
        PortIndexPacket.price v (v.index 101)=FiveScan.due (task prior) i ∧ 128≤v.index 101 ∧
        128≤v.index (v.index 101+2) ∧ 128≤v.index (v.index 101+3) ∧
        PortScanArena.Protected t D.u (x.index 2) y v ∧
        (∀ j,128≤j → j<(zone prior).R → v.index j=y.index j) ∧ v.index 87=y.index 87 :=
  first h wide h.1.toPadded.card (checkedOrder h)

#print axioms actual
end PortWorldDeadline


