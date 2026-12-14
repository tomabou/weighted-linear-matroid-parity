import PortLaneTaggedStep
import PortLaneRawContact

/-! The first real nonzero eligible entry is accepted; a zero entry
advances its own lane. The branch tests the stencil's output field. -/
namespace PortLaneProbeStep
open Lean.Grind PortChart ParityCode ParityMachine ParityPrice PortDeadlineTree
open PortDeadlineModel (HeapLayout)
open PortDeadlineWalk (Job Chain)
open PortIndexFootprint (Safe)
open PortLaneTaggedStep (Ready)
open PortLaneRAMRead (tape)
open StencilIndexState StencilRankLayout
open TensorBlocks (Table)
open FiveStore (Store)
open FiveScanIndex (depth extract)
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false

def program (tab : Table) (sender lane : Nat) :=
  PortLaneRawContact.program tab lane ;;ₚ
    fork (.zero (.reg 1)) (PortLaneTaggedStep.program sender lane) skip

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {sc : Scalars P} {u : Input F P} {x : Ctrl F P}
  {N w D : Nat} {tab : Table} {s : Store F}

theorem transported {sender lane base start border stop k : Nat} {l : HeapLayout d} {r : Route d}
    {f : Nat → Nat} {t : FiveScanIndex.Tree Nat Nat} {js : List Job} {mode row : Bool}
    {y : Ctrl F P} (h : Ready sender lane base start border stop k l r f t js mode row x)
    (ix : ∀ i≥100, y.index i=x.index i) (av : y.value=x.value)
    (alloc : y.index 60=x.index 60) (floor : y.index 87=x.index 87) :
    Ready sender lane base start border stop k l r f t js mode row y := by
  have startLane := ix lane h.laneLo
  have startSender := ix sender h.senderLo
  have laneHi : 100≤x.index lane := Nat.le_trans h.above (Nat.le_trans h.span h.record)
  have heap : l.state y=l.state x := l.state_same (fun i hi => by
    simp [PortDeadlineMerge.cell,PortDeadlineMerge.key,ix i (h.nodes i hi).1,av])
  have parent : y.index (y.index lane+1)=x.index (x.index lane+1) := by
    rw [startLane,ix _ (by omega)]
  have protectedChain : Chain y border (y.index (y.index lane+1)) js := by
    rw [parent]
    exact PortDeadlineSort.sealed_transport (fun i hi _ => (ix i (Nat.le_trans h.above hi)).symm) h.path h.sealed
  refine ⟨⟨h.geometry.high,(fun q => by rw [ix _ (h.nodes _ (l.slot_mem q)).1];exact h.geometry.slots q),
      heap ▸ h.geometry.valid⟩,startLane.trans h.stored,
    ?_,startSender.symm ▸ h.senderHi,?_,?_,?_,h.good,alloc.trans h.alloc,floor.symm ▸ h.room,
    h.senderLo,h.senderBound,h.laneLo,h.laneBound,h.well,h.nodes,h.above,h.span,
    startLane.symm ▸ h.record,startLane.symm ▸ h.inside,?_,protectedChain,parent ▸ h.sealed,h.route⟩
  · rw [startSender,startLane,ix _ (by omega)]
    exact h.source
  · rw [startSender,ix _ h.senderHi]
    exact h.tag
  · rw [startLane,ix _ (by omega)]
    exact h.direct
  · rw [startLane,ix _ (by omega)]
    exact h.cursor.transport (fun i hi _ => ix i hi)
  · rw [startLane,ix _ laneHi]
    exact h.leaf

theorem runWithFrame {sender lane base start border stop k : Nat} {l : HeapLayout d} {r : Route d}
    {f : Nat → Nat} {t : FiveScanIndex.Tree Nat Nat} {js : List Job} {mode row : Bool} {foot : Nat → Prop}
    (a : Ready sender lane base start border stop k l r f t js mode row x)
    (idx : Indexed tab N w D (tape x)) (live : Live tab s N w (tape x))
    (head : 100≤StencilPort.header tab) (cache : 100≤x.index (StencilPort.header tab+6))
    (room : N≤64*w*w)
    (chosen : x.index lane=x.index 83) (p : 100≤x.index 83)
    (left : 100≤x.index (x.index 83+2)) (right : 100≤x.index (x.index 83+3))
    (hi : PortLaneRawContact.llabel x<N) (hj : PortLaneRawContact.rlabel x<N)
    (footprint : Safe foot start f x.index t (x.index (x.index lane+4)))
    (fresh : ∀ i, start≤i → i<start+4*depth t → foot i)
    (keep : ∀ i, foot i → i∉l.cells ∧ i≠x.index lane+3 ∧ i≠x.index lane+4) :
    let value := if row then FiveStore.eval s (PortLaneRawContact.llabel x) (PortLaneRawContact.rlabel x)
                else FiveStore.eval s (PortLaneRawContact.rlabel x) (PortLaneRawContact.llabel x)
    ∃ y, Runs sc u (program tab sender lane) x y (StencilRawRead.cost tab w+80*depth t+28*d+109) ∧
      y.field 1=value ∧
      (value=0 →
        l.state y=((l.state x).set r ((extract f k t).1.map
          (fun j => (PortIndexPacket.deadline x (x.index sender) j mode,x.index lane)))).1 ∧
        PortLaneLayout.Geometry l base y ∧
        ∃ more≤4*depth t, y.index 60=start+more ∧
          Safe foot (start+more) f y.index (extract f k t).2 (y.index (x.index lane+4))) ∧
      (value≠0 → y.index 83=x.index 83 ∧ y.index 60=x.index 60 ∧ l.state y=l.state x) ∧
      (∀ i, 100≤i → i<start → i∉l.cells → i≠x.index lane+3 → i≠x.index lane+4 →
        y.index i=x.index i) := by
  dsimp only
  have tag : x.index (x.index 83+5)=PortLaneTag.word mode row := chosen ▸ a.direct
  obtain ⟨z,lookup,found,ix,_,alloc,floor,headKeep,_,weights,_,_,_⟩ :=
    PortLaneRawContact.run (sc:=sc) (u:=u) idx live head cache room a.laneLo chosen p left right hi hj tag
  have g : Ready sender lane base start border stop k l r f t js mode row z :=
    transported a ix weights alloc floor
  have hLane := ix _ a.laneLo
  have hSender := ix _ a.senderLo
  have oldCur : Safe foot start f z.index t (z.index (z.index lane+4)) := by
    have laneHi : 100≤x.index lane := by omega
    rw [hLane,ix _ (by omega)]
    exact footprint.same (fun i ih _ => ix i ih)
  by_cases zero : z.field 1=0
  · have h : test z (.zero (.reg 1)) := zero
    obtain ⟨y,tr,done,proper,rest⟩ := PortLaneTaggedStep.run (sc:=sc) (u:=u) g oldCur fresh
      (fun i ih => by rw [hLane]; exact keep i ih)
    have same : l.state z=l.state x := l.state_same (by
      intro i ih; simp [PortDeadlineMerge.cell,PortDeadlineMerge.key,ix i (a.nodes i ih).1,weights])
    have c : y.field 1=(if row then FiveStore.eval s (PortLaneRawContact.llabel x) (PortLaneRawContact.rlabel x)
      else FiveStore.eval s (PortLaneRawContact.rlabel x) (PortLaneRawContact.llabel x)) :=
      (congrFun done.field 1).trans found
    refine ⟨y,?_,c,?_,(fun fail => False.elim (fail (found.symm.trans zero))),?_⟩
    · exact (lookup.seq (Runs.yes h tr skip)).mono (by omega)
    · intro _
      rw [hLane] at rest
      have score (j : Nat) : PortIndexPacket.deadline z (z.index sender) j mode=
        PortIndexPacket.deadline x (x.index sender) j mode := by
        simp [PortIndexPacket.deadline,PortIndexPacket.price,weights,hSender]
      exact ⟨by simpa only [same,hLane,score] using done.heap,proper,rest⟩
    · intro i ih ib out a3 a4
      rw [←hLane] at a3 a4
      exact (done.lower i ih ib out a3 a4).trans (ix i ih)
  · have h : ¬test z (.zero (.reg 1)) := zero
    refine ⟨z,?_,found,(fun no => False.elim (zero (found.trans no))),
      (fun _ => ⟨headKeep,alloc,?_⟩),fun i ih _ _ _ _ => ix i ih⟩
    · exact (lookup.seq (Runs.no h (Runs.skip _ _ _) (PortLaneTaggedStep.program sender lane))).mono (by omega)
    · apply l.state_same
      intro i ih
      simp [PortDeadlineMerge.cell,PortDeadlineMerge.key,ix i (a.nodes i ih).1,weights]

theorem run {sender lane base start border stop k : Nat} {l : HeapLayout d} {r : Route d}
    {f : Nat → Nat} {t : FiveScanIndex.Tree Nat Nat} {js : List Job} {mode row : Bool} {foot : Nat → Prop}
    (a : Ready sender lane base start border stop k l r f t js mode row x)
    (idx : Indexed tab N w D (tape x)) (live : Live tab s N w (tape x))
    (head : 100≤StencilPort.header tab) (cache : 100≤x.index (StencilPort.header tab+6))
    (room : N≤64*w*w)
    (chosen : x.index lane=x.index 83) (p : 100≤x.index 83)
    (left : 100≤x.index (x.index 83+2)) (right : 100≤x.index (x.index 83+3))
    (hi : PortLaneRawContact.llabel x<N) (hj : PortLaneRawContact.rlabel x<N)
    (footprint : Safe foot start f x.index t (x.index (x.index lane+4)))
    (fresh : ∀ i, start≤i → i<start+4*depth t → foot i)
    (keep : ∀ i, foot i → i∉l.cells ∧ i≠x.index lane+3 ∧ i≠x.index lane+4) :
    let value := if row then FiveStore.eval s (PortLaneRawContact.llabel x) (PortLaneRawContact.rlabel x)
                else FiveStore.eval s (PortLaneRawContact.rlabel x) (PortLaneRawContact.llabel x)
    ∃ y, Runs sc u (program tab sender lane) x y (StencilRawRead.cost tab w+80*depth t+28*d+109) ∧
      y.field 1=value ∧
      (value=0 →
        l.state y=((l.state x).set r ((extract f k t).1.map
          (fun j => (PortIndexPacket.deadline x (x.index sender) j mode,x.index lane)))).1 ∧
        PortLaneLayout.Geometry l base y ∧
        ∃ more≤4*depth t, y.index 60=start+more ∧
          Safe foot (start+more) f y.index (extract f k t).2 (y.index (x.index lane+4))) ∧
      (value≠0 → y.index 83=x.index 83 ∧ y.index 60=x.index 60 ∧ l.state y=l.state x) := by
  obtain ⟨y,h,a,b,c,_⟩ := runWithFrame (sc:=sc) (u:=u) a idx live head cache room chosen p left right hi hj footprint fresh keep
  exact ⟨y,h,a,b,c⟩

#print axioms runWithFrame
#print axioms run
end PortLaneProbeStep
