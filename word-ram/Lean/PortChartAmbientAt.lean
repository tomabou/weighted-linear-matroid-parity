import PortChartAmbientSolve

/-! Exact pre-installation and post-basis slot sets.  The touched
old dummy columns and rows leave only after the extended pivot;
fresh dummy rows and columns were installed on reversed sides. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityBridge ParityInsertAug ParityPeelMixed ParityBud
  ParityNonzero PortChart.Logical PortSlotBijection ForestLine.Executable
  SlotReplay
open PortPivotSeries (ambient Legal)
open StencilClipSpec (agrees)
open StencilPivotQueue (Pairs)
open FiveStore (Mat eval)
set_option maxHeartbeats 2400000
set_option maxRecDepth 4900
set_option linter.unusedSectionVars false
variable {F Q P : Type} [Field F] [DecidableEq F] [IntModule Q] [LE Q] [LT Q]
  {b : Proposal F Q} {G : ParityBR.Graph Nat}
  {M : Mat F} {S : Labels} {xs : Pairs} {n i j : Nat}

variable (a : Annotated b G)
include a

theorem Annotated.layoutAll :
    ((b.B++b.N)++(b.D++b.E)++(b.U++b.W)++(b.C++b.T)).Nodup := by
  have n := (ParityConnect.relabel a.labels).nd
  rw [a.S] at n
  exact n

theorem Annotated.grid : (b.src++(b.beforeCols++b.T)).Nodup := by
  have d:=a.layoutAll
  simp only [Proposal.src,Proposal.beforeRows,Proposal.beforeCols,List.nodup_append,
    List.mem_append] at d ⊢
  grind

theorem Annotated.extendedCut :
    PortSlotExchange.Cut (chart (b.installed b.matching) b.src (b.beforeCols++b.T))
      (b.X++b.C) (b.Y++b.T) := by
  obtain ⟨x,y,_⟩:=List.nodup_append.mp (ParityAugment.disjoint a.plan.labels)
  refine ⟨x,y,?_,?_⟩
  · intro i mi
    exact (ParityPeel.split_before a.plan.labels).mem_iff.mpr (List.mem_append_right _ mi)
  intro i mi
  have old : i∈b.Z → i∈b.N := fun m=>a.plan.labels.inside m
  change i∈b.beforeCols++b.T
  simp only [Proposal.Y,Proposal.beforeCols,List.mem_append] at mi ⊢
  grind

theorem Annotated.carryOver : b.rows++b.cols⊆b.src++(b.beforeCols++b.T) := by
  intro i mi
  have base : i∈b.B'++b.N' → i∈b.B++b.N := fun m=>a.plan.labels.live.subset m
  simp only [Proposal.rows,Proposal.cols,Proposal.src,Proposal.beforeCols,Proposal.beforeRows,
    List.mem_append] at mi base ⊢
  grind

theorem Annotated.slotOnly (p : SlotReplay.Ready n S M (b.installed b.matching)
    b.src (b.beforeCols++b.T)) :
    ∃ f,Only M ((b.X++b.C).map (slot S)) ((b.Y++b.T).map (slot S)) f := by
  obtain ⟨f,h⟩:=a.installedOnly
  exact p.test a.extendedCut.2.2.1 a.extendedCut.2.2.2 h

theorem Annotated.slotPivot (p : SlotReplay.Ready n S M (b.installed b.matching)
    b.src (b.beforeCols++b.T))
    (rp : (xs.map Prod.fst).Perm ((b.X++b.C).map (slot S)))
    (cp : (xs.map Prod.snd).Perm ((b.Y++b.T).map (slot S))) (good : Legal n M xs) :
    agrees (pad b.rows b.cols b.pivot) (view (travel S xs) (ambient M xs))
      (rack b).rows (rack b).cols ∧ Disjoint (travel S xs) ∧
      ∀i∈(rack b).axes,slot (travel S xs) i<n := by
  have inc : b.cols⊆b.src++(b.beforeCols++b.T) := fun _ m=>
    a.carryOver (List.mem_append_right _ m)
  obtain ⟨ag,safe,room⟩:=p.computes a.extendedCut rp cp good a.sized.2.1 a.sized.2.2
    (ParityPeel.split_before a.plan.labels) (ParityPeel.split_after a.plan.labels) inc a.plan.post
  refine ⟨?_,safe,fun _ m=>room _ (a.carryOver ((rackAxes b).subset m))⟩
  intro i hi j hj
  have r := (rackRows b).subset hi
  have c := (rackCols b).subset hj
  rw [pad,ite_eq_left ⟨r,c⟩]
  exact ag _ (List.mem_append_left _ r) _ c

omit a

def pivotPositions (b : Proposal F Q) (xs : Pairs) := travel (Logical.initial b.src) xs

theorem fixedSlotMap (R X : List Nat) : X.map (slot (Logical.initial R))=X := by
  change X.map id=X
  exact List.map_id X

include a
theorem Annotated.rawPivot (room : ∀i∈b.src++(b.beforeCols++b.T),i<n)
    (installed : agrees (b.installed b.matching) M b.src (b.beforeCols++b.T))
    (rp : (xs.map Prod.fst).Perm (b.X++b.C)) (cp : (xs.map Prod.snd).Perm (b.Y++b.T))
    (good : Legal n M xs) :
    agrees (pad b.rows b.cols b.pivot) (view (pivotPositions b xs) (ambient M xs))
      (rack b).rows (rack b).cols ∧ Disjoint (pivotPositions b xs) ∧
      ∀i∈(rack b).axes,slot (pivotPositions b xs) i<n := by
  exact a.slotPivot (SlotReplay.Ready.begin a.grid room installed)
    (by rw [fixedSlotMap];exact rp) (by rw [fixedSlotMap];exact cp) good

#print axioms Annotated.layoutAll
#print axioms Annotated.grid
#print axioms Annotated.extendedCut
#print axioms Annotated.carryOver
#print axioms Annotated.slotOnly
#print axioms Annotated.slotPivot
#print axioms fixedSlotMap
#print axioms Annotated.rawPivot
end PortChart.Exit
