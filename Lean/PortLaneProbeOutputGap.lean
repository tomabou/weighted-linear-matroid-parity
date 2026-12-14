import PortLaneProbeOutput
import PortWorldPumpGap
import PortLaneTaggedStepGap

/-! Clone/stack gap invariant for the unmodified machine. -/
namespace PortLaneProbeOutput
open Lean.Grind PortChart ParityCode ParityMachine ParityPrice PortDeadlineTree
open PortDeadlineModel (HeapLayout)
open PortDeadlineWalk (Job Chain)
open PortIndexFootprint (Safe)
open PortLaneTaggedStep (Ready)
open PortLaneProbeStep (program transported)
open PortLaneMatrixFrame (Space Protected)
open StencilIndexState StencilRankLayout
open TensorBlocks (Table)
open FiveStore (Store)
open FiveScanIndex (depth extract)
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {sc : Scalars P} {u : Input F P} {x : Ctrl F P}
  {N w D low high : Nat} {tab : Table} {s : Store F}

theorem runGap {sender lane base start border stop k : Nat} {l : HeapLayout d} {r : Route d}
    {f : Nat → Nat} {t : FiveScanIndex.Tree Nat Nat} {js : List Job} {mode row : Bool} {foot : Nat → Prop}
    (a : Ready sender lane base start border stop k l r f t js mode row x)
    (idx : Indexed tab N w D (PortLaneRAMRead.tape x)) (live : Live tab s N w (PortLaneRAMRead.tape x))
    (head : 100≤StencilPort.header tab) (cache : 100≤x.index (StencilPort.header tab+6))
    (room : N≤64*w*w)
    (chosen : x.index lane=x.index 83) (p : 100≤x.index 83)
    (left : 100≤x.index (x.index 83+2)) (right : 100≤x.index (x.index 83+3))
    (hi : PortLaneRawContact.llabel x<N) (hj : PortLaneRawContact.rlabel x<N)
    (space : Space tab N w D low high (PortLaneRAMRead.tape x))
    (wide : 128≤StencilPort.header tab)
    (endArena : high≤PortScanArena.limit u.n low)
    (beforeBegin : low≤start)
    (heapAfter : ∀ i∈l.cells, low≤i)
    (recordAfter : low≤x.index lane)
    (aboveStack : x.index 87+2*depth t≤high)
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
      (value≠0 → y.index 83=x.index 83 ∧ y.index 60=x.index 60 ∧ l.state y=l.state x ∧
        (∀ i≥100,y.index i=x.index i)) ∧
      (∀ i, 100≤i → i<start → i∉l.cells → i≠x.index lane+3 → i≠x.index lane+4 →
        y.index i=x.index i) ∧
      Live tab s N w (PortLaneRAMRead.tape y) ∧ Indexed tab N w D (PortLaneRAMRead.tape y) ∧
      PortScanArena.Protected tab u low x y ∧
      y.index 87=x.index 87 ∧ PortWorld.Interior (start+4*depth t) x y ∧
      (value=0 → ∃ z, (∀ i≥100, z.index i=x.index i) ∧ z.value=x.value ∧
        PortLaneAdvance.Done z y l r t f start k sender lane mode) := by
  dsimp only
  have tag : x.index (x.index 83+5)=PortLaneTag.word mode row := chosen ▸ a.direct
  obtain ⟨z,lookup,found,ix,mem,alloc,floor,headKeep,lowKeep,weights,respects,zLive,zIndex⟩ :=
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
    obtain ⟨y,tr,done,proper,rest,frame,stillFloor⟩ := PortLaneTaggedStepAll.runGap (sc:=sc) (u:=u) g oldCur fresh
      (fun i ih => by rw [hLane]; exact keep i ih)
    have same : l.state z=l.state x := l.state_same (by
      intro i ih; simp [PortDeadlineMerge.cell,PortDeadlineMerge.key,ix i (a.nodes i ih).1,weights])
    have c : y.field 1=(if row then FiveStore.eval s (PortLaneRawContact.llabel x) (PortLaneRawContact.rlabel x)
      else FiveStore.eval s (PortLaneRawContact.rlabel x) (PortLaneRawContact.llabel x)) :=
      (congrFun done.field 1).trans found
    have keeps : ∀ i, Protected low high i → (PortLaneRAMRead.tape y).ix i=(PortLaneRAMRead.tape z).ix i := by
      intro i h
      change y.index i=z.index i
      rcases h with smallest | ⟨ge,out|up⟩
      · exact frame i (.inl smallest)
      · have o : i∉l.cells := by intro seen; have := heapAfter i seen; omega
        have n3 : i≠z.index lane+3 := by rw [hLane]; omega
        have n4 : i≠z.index lane+4 := by rw [hLane]; omega
        exact done.lower i ge (by omega) o n3 n4
      · exact frame i (.inr (by rw [floor]; omega))
    have space' : Space tab N w D low high (PortLaneRAMRead.tape z) := by
      have h₁ := space.headerHi
      have h₄ := ix (StencilPort.header tab+4) (by omega)
      have h₅ := ix (StencilPort.header tab+5) (by omega)
      have h₆ := ix (StencilPort.header tab+6) (by omega)
      have h₀ := ix (StencilPort.header tab+1) (by omega)
      have v3 := lowKeep 3 (.inl (by decide))
      refine ⟨space.headerHi,space.labelEnd,?_,?_,space.dirStart,space.dirEnd,space.scratch,?_,?_,?_⟩
      · simpa only [PortLaneRAMRead.tape,h₄] using! space.ownersLeft
      · simpa only [PortLaneRAMRead.tape,h₅] using! space.ownersRight
      · simpa only [PortLaneRAMRead.tape,h₀] using! space.base
      · simpa only [PortLaneRAMRead.tape,v3] using! space.vertical
      · simpa only [PortLaneRAMRead.tape,h₆] using! space.cache
    have held := PortLaneMatrixFrame.maintain space' zLive zIndex keeps (fun i _ => congrFun done.field i)
    refine ⟨y,?_,c,?_,(fun fail => False.elim (fail (found.symm.trans zero))),?_,held.1,held.2,?_,stillFloor.trans floor,?_,fun _ => ⟨z,ix,weights,done⟩⟩
    · exact (lookup.seq (Runs.yes h tr skip)).mono (by omega)
    · intro _
      rw [hLane] at rest
      have score (j : Nat) : PortIndexPacket.deadline z (z.index sender) j mode=
        PortIndexPacket.deadline x (x.index sender) j mode := by
        simp [PortIndexPacket.deadline,PortIndexPacket.price,weights,hSender]
      exact ⟨by simpa only [same,hLane,score] using! done.heap,proper,rest⟩
    · intro i ih ib out a3 a4
      rw [←hLane] at a3 a4
      exact (done.lower i ih ib out a3 a4).trans (ix i ih)
    · refine ⟨?_,(fun i hi => (congrFun done.field i).trans (mem i hi)),?_,done.result.trans respects⟩
      · intro i cut _ h
        rcases cut with m | same | top
        · exact (keeps i (.inl (by omega))).trans (lowKeep i (.inl m))
        · exact (keeps i (.inl (by omega))).trans (lowKeep i (.inr same))
        · have le : 100≤i := by omega
          have ext : Protected low high i := by
            rcases h with l | v
            · exact PortLaneMatrixFrame.below le l
            · exact PortLaneMatrixFrame.above space.scratch (by omega)
          exact (keeps i ext).trans (ix i le)
      · intro i a b
        exact (done.weights i (by rw [hLane];omega) (by rw [hLane];omega)
          (by omega) (by omega) (by omega)).trans (congrFun weights i)
    · intro i lo hi'
      have := a.inside
      exact ⟨(frame i (by rw [floor];omega)).trans (ix i (by omega)),
        (done.weights i (by omega) (by omega) (by omega) (by omega) (by omega)).trans (congrFun weights i)⟩
  · have h : ¬test z (.zero (.reg 1)) := zero
    refine ⟨z,?_,found,(fun no => False.elim (zero (found.trans no))),
      (fun _ => ⟨headKeep,alloc,?_,ix⟩),(fun i ih _ _ _ _ => ix i ih),zLive,zIndex,?_,floor,(fun i lo _ => ⟨ix i (by have := a.inside;omega),congrFun weights i⟩),fun no => False.elim (zero (found.trans no))⟩
    · exact (lookup.seq (Runs.no h (Runs.skip _ _ _) (PortLaneTaggedStep.program sender lane))).mono (by omega)
    · apply l.state_same
      intro i ih
      simp [PortDeadlineMerge.cell,PortDeadlineMerge.key,ix i (a.nodes i ih).1,weights]
    · refine ⟨?_,mem,(fun i _ _ => congrFun weights i),respects⟩
      intro i cut _ _
      rcases cut with l | a | h
      · exact lowKeep i (.inl l)
      · exact lowKeep i (.inr a)
      · exact ix i (by omega)


#print axioms runGap

end PortLaneProbeOutput
