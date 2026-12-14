import PortLaneActualWarm
import PortSeedSeries
import PortLaneProofDeadline
import PortLaneActualFirst

/-! Initial stable scan, including real cold-to-hot assembly, literal
controller relocation and recovery of the exact winning ordered pair. -/
namespace PortLaneActualDeadline
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open TensorBlocks (Table)
open StencilPort (header)
open PortLaneColdLaunch (Init)
open PortSeedPair (zone clone Full rowsAt restTree published series firstHeads)
open PortRecordBank (Trees)
open PortScanSort (levels)
open PortScanTariff (packet)
open RollKernel (Recipe)
open PortLaneProofBill (orient)
open PortLaneProofDeadline (packed)
open PortLaneActual (task value contact warm config bill)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {price : Cmd}
  {prior : PortRosterBootPC.Ready t price D x}

theorem first (h : Init (2*D.N) prior y trees) (wide : 128≤header t)
    (card : (series prior trees y).length≤D.N*D.N)
    (order : (series prior trees y).map PortSeedPair.erase=(FiveScan.order (task prior)).map (packed (task prior))) :
    ∃ v, Runs D.sc D.u (contact t) y v
      ((8*D.N+6*(FiveScan.reads (task prior)+1))*packet t D.u.n) ∧
      v.index 103=(if (FiveScan.run (task prior)).winner.isSome then 2 else 1) ∧
      ∀ i, (FiveScan.run (task prior)).winner=some i →
        PortLaneWholeOutput.decoded v=orient (task prior) i ∧ v.field 1=FiveScan.lookup (task prior) i ∧
        PortIndexPacket.price v (v.index 101)=FiveScan.due (task prior) i ∧ 128≤v.index 101 ∧
        128≤v.index (v.index 101+2) ∧ 128≤v.index (v.index 101+3) ∧
        PortScanArena.Protected t D.u (x.index 2) y v ∧
        (∀ j,128≤j → j<x.index 2 → v.index j=y.index j) ∧ v.index 87=y.index 87 := by
  obtain ⟨w,hot,p⟩ := PortSeedPair.warmHeads h
  have sent := warm h wide p card
  obtain ⟨v,trace,ans,lab⟩ := PortLaneProofDeadline.byProjected (sc:=D.sc)
    (config h wide) (task prior) (series prior trees y) order (fun i _ => value i) sent
  have pay := bill h wide (FiveScan.reads (task prior))
  refine ⟨v,?_,ans,lab⟩
  unfold contact
  refine (hot.seq trace).mono ?_
  rw [Nat.add_mul (8*D.N)]
  omega

theorem firstPC (a : Recipe .rect (2*k) (4*k+1))
    {prior : PortRosterBootPC.Ready a.tab price D x} (h : Init (2*D.N) prior y trees)
    (wide : 128≤header a.tab) (card : (series prior trees y).length≤D.N*D.N)
    (order : (series prior trees y).map PortSeedPair.erase=(FiveScan.order (task prior)).map (packed (task prior)))
    (reject ret done : Nat) (left right gap tail : Program)
    (pc : y.pc=PortLaneColdLaunch.cursor a price+left.length) :
    ∃ v i, Segment
      (PortController.step (PortTracked.body a price reject ret
        (PortLaneColdLaunch.middle a price
          (left ++ PortNativePC.codeSite (PortLaneColdLaunch.cursor a price+left.length)
            (contact a.tab) done ++ right)) gap tail) D.sc D.u) y v i ∧
      i≤(8*D.N+6*(FiveScan.reads (task prior)+1))*packet a.tab D.u.n+1 ∧
      v.pc=done ∧
      v.index 103=(if (FiveScan.run (task prior)).winner.isSome then 2 else 1) ∧
      ∀ i, (FiveScan.run (task prior)).winner=some i →
        PortLaneWholeOutput.decoded v=orient (task prior) i ∧ v.field 1=FiveScan.lookup (task prior) i ∧
        PortIndexPacket.price v (v.index 101)=FiveScan.due (task prior) i ∧ 128≤v.index 101 ∧
        128≤v.index (v.index 101+2) ∧ 128≤v.index (v.index 101+3) ∧
        PortScanArena.Protected a.tab D.u (x.index 2) y v ∧
        (∀ j,128≤j → j<x.index 2 → v.index j=y.index j) ∧ v.index 87=y.index 87 := by
  obtain ⟨v,w,m,r⟩ := first h wide card order
  obtain ⟨i,trace,paid⟩ := PortLaneColdPC.segment a price reject ret done left right gap tail w pc
  refine ⟨jump v done,i,trace,paid,rfl,m,?_⟩
  intro q won
  obtain ⟨pair,fval,key,high,le,re,keep,tape,floor⟩ := r q won
  exact ⟨pair,fval,key,high,le,re,⟨keep.idx,keep.mem,keep.val,keep.res⟩,tape,floor⟩

theorem checkedOrder (h : Init (2*D.N) prior y trees) :
    (series prior trees y).map PortSeedPair.erase=(FiveScan.order (task prior)).map (packed (task prior)) :=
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
        (∀ j,128≤j → j<x.index 2 → v.index j=y.index j) ∧ v.index 87=y.index 87 :=
  first h wide h.1.toPadded.card (checkedOrder h)

theorem actualPC (a : Recipe .rect (2*k) (4*k+1))
    {prior : PortRosterBootPC.Ready a.tab price D x} (h : Init (2*D.N) prior y trees)
    (wide : 128≤header a.tab) (reject ret done : Nat) (left right gap tail : Program)
    (pc : y.pc=PortLaneColdLaunch.cursor a price+left.length) :
    ∃ v i, Segment
      (PortController.step (PortTracked.body a price reject ret
        (PortLaneColdLaunch.middle a price
          (left ++ PortNativePC.codeSite (PortLaneColdLaunch.cursor a price+left.length)
            (contact a.tab) done ++ right)) gap tail) D.sc D.u) y v i ∧
      i≤(8*D.N+6*(FiveScan.reads (task prior)+1))*packet a.tab D.u.n+1 ∧
      v.pc=done ∧
      v.index 103=(if (FiveScan.run (task prior)).winner.isSome then 2 else 1) ∧
      ∀ i, (FiveScan.run (task prior)).winner=some i →
        PortLaneWholeOutput.decoded v=orient (task prior) i ∧ v.field 1=FiveScan.lookup (task prior) i ∧
        PortIndexPacket.price v (v.index 101)=FiveScan.due (task prior) i ∧ 128≤v.index 101 ∧
        128≤v.index (v.index 101+2) ∧ 128≤v.index (v.index 101+3) ∧
        PortScanArena.Protected a.tab D.u (x.index 2) y v ∧
        (∀ j,128≤j → j<x.index 2 → v.index j=y.index j) ∧ v.index 87=y.index 87 :=
  firstPC a h wide h.1.toPadded.card (checkedOrder h) reject ret done left right gap tail pc

#print axioms actual
#print axioms actualPC
#print axioms first
#print axioms firstPC
end PortLaneActualDeadline
