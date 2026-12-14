import PortSeedOrderExact

/-! End-to-end identity of the actual materialized rows, including their
orientation and scalar deadline. No permutation or tie-breaking freedom
remains; the order is exactly the reference order. -/
/-! A full literal row-initialization episode: strict price cut followed by the first ordered extraction and update. -/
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
open PortDeadlineHeap (spine head)
open PortLaneDirectory (Directory)
open PortLaneHeaders (Headers)
open PortLaneLayout (Geometry)
open FiveScanIndex (Good depth)
open PortLaneDirectory (replaceAt)
open PortLaneLayout (record)
open PortSeedThreshold (Edited source root clipped)
open PortIndexPacket (price deadline)
open ParityPrice (Lex)
open FiveScanIndex (extract)
open PortLaneAdvance (Done)
open PortLaneOrder (mergeRows ordered columns)
open PortLaneRoutes (ordinal routeAt)
open PortDeadlineTree (Entry Route)

def erase (v : Entry (Lex P) × (Nat×Nat)) := (v.1.1,v.2)

theorem ordinalEq {d : Nat} (r : Route d) : ord r=ordinal r := by
  induction r <;> simp [ord,ordinal, *]

theorem Padded.listed (h : Padded prior y trees) :
    (List.range (2^(zone prior).depth)).map (fun i =>
      monetary prior trees y (routeAt (zone prior).depth i)) =
    (queue prior).map (reference prior.toSorted.sample.shot.task) ++
      List.replicate (2^(zone prior).depth-(queue prior).length) [] := by
  have dim := h.maxQueue.1
  apply List.ext_getElem
  · simp;omega
  intro i h₁ _
  rw [List.getElem_map,List.getElem_range]
  simp only [List.length_map,List.length_range] at h₁
  have p := PortLaneRoutes.exactAt h₁
  rw [←ordinalEq] at p
  by_cases m : i<(queue prior).length
  · rw [List.getElem_append_left (by simpa using! m),List.getElem_map,
      h.moneyAt (by rw [p];exact m),pick,p,pickAt,dite_eq_left m]
  rw [List.getElem_append_right (by simp;omega),List.getElem_replicate,
    zeroRow trees y (by rw [p];exact m)]

theorem Padded.mapped (h : Padded prior y trees) :
    (columns (rowsAt prior trees y)).map (List.map erase)=
      (queue prior).map (reference prior.toSorted.sample.shot.task) ++
        List.replicate (2^(zone prior).depth-(queue prior).length) [] := by
  rw [←h.listed,rowsAt,PortLaneBookInit.rows,PortLaneCanonical.columns,List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,List.map_map]
  exact List.map_id _

theorem Padded.projected (h : Padded prior y trees) :
    (series prior trees y).map erase=
      (FiveScan.order prior.toSorted.sample.shot.task).map (project prior.toSorted.sample.shot.task) := by
  rw [series,PortLaneOrder.ordered_eq,PortLaneProjectOrder.map_mergeRows
    (a:=PortLaneOrder.compare) (b:=cheap) erase _ (fun _ _ _ _=>rfl),
    h.mapped,PortLaneProjectOrder.empty,referenceOrder]

theorem Padded.card (h : Padded prior y trees) :
    (series prior trees y).length≤D.N*D.N := by
  have e := congrArg List.length h.projected
  rw [List.length_map,List.length_map] at e
  rw [e,(FiveScan.order_perm _).length_eq]
  apply Nat.le_trans (List.length_filter_le _ _)
  rw [FiveScan.extent]
  have v : prior.toSorted.sample.shot.task.xs.length≤D.N := by
    have := span prior;unfold Job.N;omega
  exact Nat.mul_le_mul v v

#print axioms ordinalEq
#print axioms Padded.listed
#print axioms Padded.mapped
#print axioms Padded.projected
#print axioms Padded.card

end PortSeedPair
