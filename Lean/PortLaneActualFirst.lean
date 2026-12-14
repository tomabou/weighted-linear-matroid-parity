import PortLaneActualWarm
import PortSeedSeries
import PortLaneProofBill

/-! Initial stable scan, including real cold-to-hot assembly, literal
controller relocation and recovery of the exact winning ordered pair. -/
namespace PortLaneActual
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
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {price : Cmd}
  {prior : PortRosterBootPC.Ready t price D x}

abbrev task (prior : PortRosterBootPC.Ready t price D x) := prior.toSorted.sample.shot.task

theorem value (e : Nat×Nat) :
    FiveStore.eval (PortScanRecovered.start D) (orient (task prior) e).1 (orient (task prior) e).2
      =FiveScan.lookup (task prior) e := by
  rw [FiveStore.initial_exact]
  have q : (task prior).M=(PortPivot.phase2 D.u D.d).M := by
    change (PortLaunch.desk D.u D.sc t x).shelf.M=_
    rw [prior.toSorted.panel]
  rw [FiveScan.lookup,q]
  unfold orient
  cases (task prior).g.pos e.1 <;> rfl

def contact (t : Table) := firstHeads ;;ₚ PortLaneScanRun.program t 102

theorem first (h : Init (2*D.N) prior y trees) (wide : 128≤header t)
    (card : (series prior trees y).length≤D.N*D.N)
    (order : (series prior trees y).map Prod.snd=(FiveScan.order (task prior)).map (orient (task prior))) :
    ∃ v, Runs D.sc D.u (contact t) y v
      ((8*D.N+6*(FiveScan.reads (task prior)+1))*packet t D.u.n) ∧
      v.index 103=(if (FiveScan.run (task prior)).winner.isSome then 2 else 1) ∧
      ∀ i, (FiveScan.run (task prior)).winner=some i →
        PortLaneWholeOutput.decoded v=orient (task prior) i ∧ v.field 1=FiveScan.lookup (task prior) i := by
  obtain ⟨w,hot,p⟩ := PortSeedPair.warmHeads h
  have sent := warm h wide p card
  obtain ⟨v,trace,ans,lab⟩ := PortLaneProofBill.byProjected (sc:=D.sc)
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
    (order : (series prior trees y).map Prod.snd=(FiveScan.order (task prior)).map (orient (task prior)))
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
        PortLaneWholeOutput.decoded v=orient (task prior) i ∧ v.field 1=FiveScan.lookup (task prior) i := by
  obtain ⟨v,w,m,r⟩ := first h wide card order
  obtain ⟨i,trace,paid⟩ := PortLaneColdPC.segment a price reject ret done left right gap tail w pc
  exact ⟨jump v done,i,trace,paid,rfl,m,r⟩

theorem checkedOrder (h : Init (2*D.N) prior y trees) :
    (series prior trees y).map Prod.snd=(FiveScan.order (task prior)).map (orient (task prior)) := by
  calc
    (series prior trees y).map Prod.snd =
        ((series prior trees y).map PortSeedPair.erase).map Prod.snd := by rw [List.map_map];rfl
    _ = ((FiveScan.order (task prior)).map (PortSeedPair.project (task prior))).map Prod.snd := by
      rw [h.1.toPadded.projected]
    _ = (FiveScan.order (task prior)).map (orient (task prior)) := by rw [List.map_map];rfl

theorem actual (h : Init (2*D.N) prior y trees) (wide : 128≤header t) :
    ∃ v, Runs D.sc D.u (contact t) y v
      ((8*D.N+6*(FiveScan.reads (task prior)+1))*packet t D.u.n) ∧
      v.index 103=(if (FiveScan.run (task prior)).winner.isSome then 2 else 1) ∧
      ∀ i, (FiveScan.run (task prior)).winner=some i →
        PortLaneWholeOutput.decoded v=orient (task prior) i ∧ v.field 1=FiveScan.lookup (task prior) i :=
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
        PortLaneWholeOutput.decoded v=orient (task prior) i ∧ v.field 1=FiveScan.lookup (task prior) i :=
  firstPC a h wide h.1.toPadded.card (checkedOrder h) reject ret done left right gap tail pc

#print axioms actual
#print axioms actualPC
#print axioms value
#print axioms first
#print axioms firstPC
end PortLaneActual
