import PortSeedProjection

/-! Stable lane order. The compressed input erases only lanes which are
empty in the actual logical tournament. Left-biased ties are preserved. -/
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
open FiveScan (Task high stream group)
open PortLaneOrder (mergeRows)
open PortLaunch (orderedR orderedC)
variable (a : Task Nat Nat (Lex P) F)

def cheap (i j : Lex P × (Nat×Nat)) := decide (i.1≤j.1)

def paired (a : Task Nat Nat (Lex P) F) (xs : List Nat) :=
  xs.flatMap fun i =>
    [reference a ⟨i,true,true⟩, reference a ⟨i,false,true⟩]

theorem pairedEq (xs : List Nat) (s : Bool) :
    (picks s xs).map (reference a)=paired a xs := by
  rw [picks,List.map_flatMap]
  rfl

theorem noStream (i : Nat) (b s : Bool) (h : a.g.role i≠.plus) :
    reference a ⟨i,b,s⟩=[] := by
  have w : stream a (i,group a b)=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro e m good
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
    simp [FiveScan.eligible,h] at good
  simp only [reference,w,List.map_nil]

theorem deleted (xs : List Nat) :
    mergeRows cheap (paired a (xs.filter (high a)))=mergeRows cheap (paired a xs) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.filter_cons]
    by_cases h : a.g.role i=.plus
    · rw [ite_eq_left (by simp [high,h])]
      simp only [paired,List.flatMap_cons,List.cons_append,List.nil_append,mergeRows] at ih ⊢
      rw [ih]
    rw [ite_eq_right (by simp [high,h]),ih]
    simp [paired,noStream a i _ _ h,mergeRows]

theorem splitLabels {R C : List Nat} (axes : a.xs=R++C)
    (loc : ∀ i,a.g.pos i=decide (i∈R)) (n : (R++C).Nodup) :
    labels a true true ++ labels a true false = a.xs.filter (high a) := by
  have no (i) (m : i∈C) : i∉R := fun g => (List.nodup_append.mp n).2.2 i g i m rfl
  have first : R.filter (chosen a true true) = R.filter (high a) := by
    apply List.filter_congr
    intro i m
    cases ht : a.g.role i <;> simp [PortRecordBank.chosen,high,loc,m,ht]
  have last : C.filter (chosen a true false) = C.filter (high a) := by
    apply List.filter_congr
    intro i m
    cases ht : a.g.role i <;> simp [PortRecordBank.chosen,high,loc,no i m,ht]
  have empty : C.filter (chosen a true true)=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro i m
    simp [PortRecordBank.chosen,loc,no i m]
  have zero : R.filter (chosen a true false)=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro i m
    simp [PortRecordBank.chosen,loc,m]
  rw [labels,labels,axes,List.filter_append,List.filter_append,List.filter_append,first,last,empty,zero]
  simp

theorem logical :
    (FiveScan.order a).map (project a) = mergeRows cheap (paired a a.xs) := by
  have count : (FiveScan.lanes a).length≤2^FiveScan.levels a := by
    rw [FiveScan.lanes,FiveScan.two]
    exact Nat.le_of_lt Nat.lt_log2_self
  have trans : ∀ i j k, FiveScan.earlier a i j → FiveScan.earlier a j k → FiveScan.earlier a i k := by
    intro i j k e f
    simp only [FiveScan.earlier,decide_eq_true_eq] at *
    grind
  have total : ∀ i j, FiveScan.earlier a i j ∨ FiveScan.earlier a j i := by
    intro i j
    simp only [FiveScan.earlier,decide_eq_true_eq]
    grind
  rw [FiveScan.order,FiveScan.tournament,PortLaneOrder.built _ _ _ trans total (FiveScan.cursor a)
    _ _ count, PortLaneProjectOrder.map_mergeRows (a:=FiveScan.earlier a) (b:=cheap) (project a) _ (fun _ _ _ _=>rfl)]
  simp only [FiveScan.lanes,List.map_flatMap]
  rfl

theorem referenceOrder (prior : PortRosterBootPC.Ready t price D x) :
    (FiveScan.order prior.toSorted.sample.shot.task).map (project prior.toSorted.sample.shot.task) =
      mergeRows cheap ((queue prior).map (reference prior.toSorted.sample.shot.task)) := by
  have h := splitLabels prior.toSorted.sample.shot.task (R:=orderedR D) (C:=orderedC D)
    rfl (fun _=>rfl) (PortLaunch.canonicalAxes D).1.1
  rw [logical,queue,schedule,List.map_append,pairedEq,pairedEq,
    ←show ∀ s t,paired prior.toSorted.sample.shot.task (s++t)=
      paired prior.toSorted.sample.shot.task s ++ paired prior.toSorted.sample.shot.task t
      from fun s t => List.flatMap_append,labelsOf,labelsOf,h,deleted]

#print axioms pairedEq
#print axioms noStream
#print axioms deleted
#print axioms splitLabels
#print axioms logical
#print axioms referenceOrder

end PortSeedPair
