import PortSeedRoute

/-! Each active route is a genuine positive sender on its actual side. Dummy routes use a real address and cannot introduce a chart read. -/
namespace PortSeedPair
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRecordBank (Trees)
open PortLaunch.Records (base)
open PortScanRecovered (Ready)
open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 1400000

variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : PortRosterBootPC.Ready t price D x}

open PortRecordBank (chosen labels ofLabels)
open PortLaunch.Records (ptr)
open PortRecordRoute (ord)
open FiveScanIndex (Tree items)
open FiveScanFast (axis)
set_option linter.unusedSectionVars false

def lifted (prior : PortRosterBootPC.Ready t price D x) :=
  PortScanLift.task (base t D) prior.toSorted.sample.shot.task

def rootTree (prior : PortRosterBootPC.Ready t price D x) (trees : Trees) (r : Way prior) :
    Tree Nat Nat :=
  if ord r<(queue prior).length then trees (pick prior r).direct (!(pick prior r).row)
  else .nil

theorem liftedSize (prior : PortRosterBootPC.Ready t price D x) :
    (lifted prior).xs.length≤4*D.u.n := by rw [lifted,PortScanLift.size]; exact span prior

theorem Padded.inverted (h : Padded prior y trees) {i : Nat} (m : i∈(lifted prior).xs) :
    128≤i ∧ i+1<x.index 2 ∧ y.index i=(lifted prior).g.block i+1 ∧
    y.index (i+1)=PortScanLift.raw (PortLaunch.Records.base t D) i ∧ y.index (i+1)<D.N ∧
    PortIndexPacket.price y i=(lifted prior).g.h i := by
  obtain ⟨_,l,g,k,q⟩ := h.heap.words.lifted m
  refine ⟨?_,l,g,k,?_,q⟩
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
    have := PortLaunch.Records.apart t D
    have := D.positive
    unfold ptr PortLaunch.Records.base;unfold Job.N at *;omega
  rw [k]
  obtain ⟨j,r,rfl⟩ := List.mem_map.mp m
  rw [PortScanLift.name]
  exact List.mem_range.mp ((PortLaunch.canonicalAxes D).1.2 r)

theorem queueEntry {a : Pick} (m : a∈queue prior) :
    a.label∈prior.toSorted.sample.shot.task.xs ∧
    prior.toSorted.sample.shot.task.g.role a.label=.plus ∧
    prior.toSorted.sample.shot.task.g.pos a.label=a.row := by
  have each (row : Bool) (g : a∈picks row (labelsOf prior row)) :
      a.label∈labelsOf prior a.row := by
    obtain ⟨i,h,k⟩ := List.mem_flatMap.mp g
    simp only [List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with rfl|rfl <;> exact h
  have k : a.label∈labelsOf prior a.row :=
    (List.mem_append.mp m).elim (each true) (each false)
  have j := (List.mem_filter.mp k).2
  simp only [PortRecordBank.chosen,FiveScan.high,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq] at j
  exact ⟨ofLabels k,j.2,j.1.1⟩

theorem senderOn {r : Way prior} (m : ord r<(queue prior).length) :
    speaker prior r∈(lifted prior).xs ∧ (lifted prior).g.role (speaker prior r)=.plus ∧
    (lifted prior).g.pos (speaker prior r)=(pick prior r).row := by
  have k : pick prior r∈queue prior := by
    rw [pick,pickAt,dite_eq_left m];exact List.getElem_mem _
  obtain ⟨e,c,d⟩ := queueEntry k
  simp only [speaker,lifted,PortScanLift.task,Function.comp_apply,PortScanLift.name,c,d]
  exact ⟨List.mem_map.mpr ⟨_,e,rfl⟩,trivial,trivial⟩

theorem senderMem (prior : PortRosterBootPC.Ready t price D x) (r : Way prior) :
    speaker prior r∈(lifted prior).xs := by
  by_cases m : ord r<(queue prior).length
  · exact (senderOn m).1
  have o : 0∈prior.toSorted.sample.shot.task.xs := by
    obtain ⟨_,l,b⟩ := PortLaunch.canonicalAxes D
    apply (l.append b).symm.subset
    apply (PortLaunch.partition D).mem_iff.mp
    exact List.mem_range.mpr (by unfold PortController.span;have := D.positive;omega)
  rw [speaker,pick,pickAt,dite_eq_right m]
  exact List.mem_map.mpr ⟨0,o,rfl⟩

theorem Padded.bankList (h : Padded prior y trees) {r : Way prior}
    (m : ord r<(queue prior).length) :
    items (rootTree prior trees r)=axis (lifted prior) (pick prior r).direct
      (!(lifted prior).g.pos (speaker prior r)) := by
  rw [rootTree,ite_eq_left m,(senderOn m).2.2]
  exact (h.heap.bank _ _).exactOrder

theorem Padded.rootMem (h : Padded prior y trees) (r : Way prior) :
    ∀ i∈items (rootTree prior trees r),i∈(lifted prior).xs := by
  intro i m
  by_cases hit : ord r<(queue prior).length
  · rw [h.bankList hit] at m
    exact ofLabels ((PortRecordBank.permLabels _ _ _).mem_iff.mp m)
  rw [rootTree,ite_eq_right hit] at m
  contradiction

#print axioms liftedSize
#print axioms Padded.inverted
#print axioms queueEntry
#print axioms senderOn
#print axioms senderMem
#print axioms Padded.bankList
#print axioms Padded.rootMem

end PortSeedPair
