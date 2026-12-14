import PortLaneStep
import PortLaneSafeAdvance
import PortLaneAdvance
import PortLaneLayout
import PortLaneMode

/-! A repeated row step reads the active lane, forbidden block, cursor,
and multiplier from its physical record. The proof ties their actual
values to the lane, then invokes the exact charged packet/controller. -/
namespace PortLaneSafeStep
open Lean.Grind PortChart ParityCode ParityMachine ParityPrice PortDeadlineTree
open PortDeadlineModel (HeapLayout)
open PortDeadlineWalk (Job Chain)
open PortIndexFootprint (Safe)
open PortLaneStep (program Ready)
open PortIndexLoop (Entered)
open FiveScanIndex (depth)
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

theorem run {sender lane base start border stop k : Nat} {l : HeapLayout d} {r : Route d}
    {f : Nat → Nat} {t : FiveScanIndex.Tree Nat Nat} {js : List Job} {mode : Bool} {foot : Nat → Prop}
    (a : Ready sender lane base start border stop k l r f t js mode x)
    (footprint : Safe foot start f x.index t (x.index (x.index lane+4)))
    (fresh : ∀ i, start≤i → i<start+4*depth t → foot i)
    (protect : ∀ i, foot i → i∉l.cells ∧ i≠x.index lane+3 ∧ i≠x.index lane+4) :
    ∃ y, Runs sc u (program sender lane) x y (80*depth t+28*d+66) ∧
      PortLaneAdvance.Done x y l r t f start k sender lane mode ∧ PortLaneLayout.Geometry l base y ∧
      ∃ more≤4*depth t, y.index 60=start+more ∧
        Safe foot (start+more) f y.index (FiveScanIndex.extract f k t).2 (y.index (x.index lane+4)) := by
  have laneRec : 100≤x.index lane := Nat.le_trans a.above (Nat.le_trans a.span a.record)
  have ltag : x.index (x.index (x.index lane+2))=k+1 := a.source ▸ a.tag
  have sb : 100≤start := Nat.le_of_lt (Nat.lt_of_le_of_lt a.senderLo a.senderBound)
  obtain ⟨z,hz,zKeep,pre,zz,top⟩ := PortLaneEnter.run (sc:=sc) (u:=u) (x:=x)
    a.laneLo laneRec (a.source ▸ a.senderHi) ltag a.cursor sb a.alloc (Nat.le_trans (Nat.le_add_right _ _) a.room)
  let b := after sc z (PortLaneMode.load lane)
  have zp : z.index lane=x.index lane := zKeep.keep lane a.laneLo
  obtain ⟨_,bKeep,bVal,bField,bResult⟩ := PortLaneMode.static (sc:=sc) (x:=z) a.laneLo (zp.symm ▸ laneRec)
  have hold (i : Nat) (hi : 100≤i) : b.index i=x.index i :=
    (bKeep i (by omega) (by omega)).trans (zKeep.keep i hi)
  have bb (i : Nat) (i85 : i≠85) (i94 : i≠94) : b.index i=z.index i := bKeep i i85 i94
  have bEnter : PortIndexSafeLoop.Entered foot start k f t [] b := by
    refine ⟨pre.hi,?_,?_,(bb 64 (by decide) (by decide)).trans pre.forbid,
      (bb 65 (by decide) (by decide)).trans pre.zero,(bb 84 (by decide) (by decide)).trans pre.one,
      (bb 83 (by decide) (by decide)).trans pre.answer,(bb 86 (by decide) (by decide)).trans pre.tail⟩
    · rw [bb 91 (by decide) (by decide),zKeep.cursor]
      exact footprint.same (fun i hi _ => hold i hi)
    · rw [bb 93 (by decide) (by decide)]
      exact .nil pre.trail.room
  have bStart := (bb 60 (by decide) (by decide)).trans zz
  have bTop : b.index 93=b.index 87 := by rw [bb 93 (by decide) (by decide),bb 87 (by decide) (by decide),top]
  have bRoom : start+4*depth t≤b.index 87 := by rw [bb 87 (by decide) (by decide),zKeep.floor];exact a.room
  have bst : l.state b=l.state x := PortLaneAdvance.state_same l
    (fun i h => hold i (a.nodes i h).1)
    (fun i h => by
      rcases PortLaneLayout.apart a.geometry r i h with zero | eq | good
      · exact .inl zero
      · rw [eq,←a.stored]; exact .inr laneRec
      · exact .inr good.1)
    (fun i _ => congrFun (bVal.trans zKeep.value) i)
  have stag : b.index sender=x.index sender := hold _ a.senderLo
  have bLane : b.index lane=x.index lane := hold _ a.laneLo
  have bLeaf : b.index (b.index lane)=l.slot r := by rw [bLane,hold _ laneRec];exact a.leaf
  have bParent : b.index (b.index lane+1)=x.index (x.index lane+1) := by rw [bLane,hold _ (by omega)]
  have bPath : Chain b border (b.index (b.index lane+1)) js := by
    rw [bParent]
    exact PortDeadlineSort.sealed_transport (fun i lo _ => (hold i (Nat.le_trans a.above lo)).symm) a.path a.sealed
  have bSeal : PortDeadlineSort.Sealed border stop (b.index (b.index lane+1)) js :=
    bParent ▸ a.sealed
  have bAway : ∀ i∈l.cells, PortLaneState.Away (b.index lane) (b.index i) := by
    intro i hi
    rw [bLane,a.stored,hold i (a.nodes i hi).1]
    exact PortLaneLayout.apart a.geometry r i hi
  have bSafe : (l.state b).Valid := by rw [bst];exact a.geometry.valid
  have bUnique : ∀ q, q≠r → ∀ w, (l.state b).at q=some w → w.2≠b.index lane := by
    rw [bst,bLane,a.stored]
    exact fun q h w hw => PortLaneLayout.unique a.geometry r q h w hw
  obtain ⟨y,hy,endB,gapped⟩ := PortLaneSafeAdvance.run (sc:=sc) (u:=u) (x:=b) sender lane mode l r
    bEnter a.good bStart bTop bRoom a.senderLo a.senderBound (stag.symm ▸ a.senderHi)
    a.laneLo a.laneBound a.well a.nodes a.above a.span (bLane.symm ▸ a.record)
    (by rw [bLane];exact a.inside) bLeaf bPath bSeal a.route bAway bSafe bUnique fresh
    (fun i hi => by rw [bLane]; exact protect i hi)
  have dir : z.index (z.index lane+5)=if mode then 1 else 0 := by
    rw [zp,zKeep.keep _ (by omega)]
    exact a.direct
  have modeRun : Runs sc u (if mode then PortLaneAdvance.program sender lane true else
    PortLaneAdvance.program sender lane false) b y (80*depth t+28*d+42) := by
    cases mode <;> exact hy
  have whole := hz.seq (PortLaneMode.branch (sc:=sc) (u:=u) a.laneLo (zp.symm ▸ laneRec)
    pre.zero dir modeRun)
  have margin : 14+(80*depth t+28*d+42+10)=80*depth t+28*d+66 := by omega
  rw [margin] at whole
  have values : b.value=x.value := bVal.trans zKeep.value
  have key (j : Nat) : PortIndexPacket.deadline b (b.index sender) j mode=
    PortIndexPacket.deadline x (x.index sender) j mode := by
    simp [PortIndexPacket.deadline,PortIndexPacket.price,values,stag]
  have heap : l.state y=((l.state x).set r ((FiveScanIndex.extract f k t).1.map
        (fun j => (PortIndexPacket.deadline x (x.index sender) j mode,x.index lane)))).1 := by
    simpa only [bst,bLane,key] using endB.heap
  have result : PortLaneAdvance.Done x y l r t f start k sender lane mode := by
    exact ⟨heap,endB.valid,by simpa only [bLane] using endB.receiver,
      by simpa only [bLane] using endB.cursor,
      (fun i hi hz out h3 h4 =>
        (endB.lower i hi hz out (bLane.symm ▸ h3) (bLane.symm ▸ h4)).trans (hold i hi)),
      (fun i h0 h1 h7 h8 h9 =>
        (endB.weights i (bLane.symm ▸ h0) (bLane.symm ▸ h1) h7 h8 h9).trans (congrFun values i)),
      endB.field.trans (bField.trans zKeep.field),endB.result.trans (bResult.trans zKeep.result)⟩
  have newSlots : PortLaneLayout.Geometry l base y := by
    apply PortLaneLayout.slots_stable a.geometry r
      ((FiveScanIndex.extract f k t).1.map (fun j => PortIndexPacket.deadline x (x.index sender) j mode))
    simpa only [List.map_map,Option.map_map,Function.comp_def,a.stored] using heap
  exact ⟨y,whole,result,newSlots,by simpa only [bLane] using gapped⟩

#print axioms run
end PortLaneSafeStep
