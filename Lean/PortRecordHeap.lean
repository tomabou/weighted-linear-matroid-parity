import PortDeadlineHeap
import PortDeadlineSort
import PortDeadlineClear
import PortRecordBatch

/-! Physical heap writes preserve every high word outside the *actual*
node set. The weaker split at descriptor start cannot by itself justify
preservation of the endpoint payloads, which may precede all nodes. -/
namespace PortDeadlineModel
open Lean.Grind PortDeadlineTree PortDeadlineMerge PortDeadlineWalk PortDeadlineUpdate
open PortChart ParityCode
open ParityPrice (Lex)
set_option maxHeartbeats 1700000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P]
  [DecidableLE P] [Std.IsLinearOrder P] {d : Nat}

theorem physicalOutside {sc : Scalars P} {u : Input F P} {x : Ctrl F P}
    (l : HeapLayout d) (p : Route d) {cutoff : Nat} {js : List Job}
    (well : l.Valid) (above : ∀ i∈l.cells, 100≤i)
    (leafAddr : x.index 72=l.slot p) (leafBelow : x.index 72<cutoff)
    (sep : 100≤cutoff) (actual : Chain x cutoff (x.index 70) js)
    (parentPath : js.map Job.model=l.jobs p) :
    ∃ y, Runs sc u PortDeadlineUpdate.program x y (28*d+4) ∧
      l.state y=((l.state x).set p (cand x (x.index 71))).1 ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result ∧
      (∀ i, 82<i → i∉l.cells → y.index i=x.index i) ∧
      (∀ i<73, y.index i=x.index i) := by
  have low : 100≤x.index 72 := leafAddr ▸ above _ (l.slot_mem p)
  obtain ⟨y,h,_,val,field,res,out,lowRegs⟩ :=
    PortDeadlineUpdate.runsWithFrame (sc:=sc) (u:=u) sep low leafBelow actual
  have count := l.job_count p
  rw [←parentPath,List.length_map] at count
  rw [count] at h
  refine ⟨y,h,?_,val,field,res,?_,lowRegs⟩
  rotate_left
  · intro i hi away
    have ne (j : Job) (mem : j∈js) : i≠j.dst := by
      intro eq
      apply away
      rw [eq]
      have used : Job.model j ∈ l.jobs p := by
        rw [←parentPath]
        exact List.mem_map.mpr ⟨j,mem,rfl⟩
      exact l.job_dest p (j:=Job.model j) used
    have lf : i≠x.index 72 := fun eq => away ((eq.trans leafAddr).symm ▸ l.slot_mem p)
    rw [out i hi,replay_identity _ _ _ ne]
    simp [setI,ParityMachine.put,lf]
  let z := setI x (x.index 72) (x.index 71)
  have vz : (replay z js).value=x.value := by
    have fixed (q : Ctrl F P) (ts : List Job) : (replay q ts).value=q.value := by
      induction ts generalizing q with
      | nil => rfl
      | cons _ _ ih => exact ih _
    exact fixed z js
  have eq : l.state y=l.state (replay z js) := l.state_same (fun i hi => by
    have e := out i (by have := above i hi;omega)
    change y.index i=(replay z js).index i at e
    simp [cell,PortDeadlineMerge.key,e,val,vz])
  rw [eq,←replay_model z js,parentPath]
  have z' : z=setI x (l.slot p) (x.index 71) := by unfold z;rw [leafAddr]
  rw [z']
  exact replay_set l p x _ well

#print axioms physicalOutside

end PortDeadlineModel
