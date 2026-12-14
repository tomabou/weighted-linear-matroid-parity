import PortLaneUpdate
import PortLaneSelect

/-! The actual packet and the actual lane repair execute in a single
controller command. Selection returns an endpoint or exhaustion, not
an independently supplied successful endpoint. -/
namespace PortLaneAdvance
open Lean.Grind PortChart ParityCode ParityMachine ParityPrice PortDeadlineTree
open PortDeadlineModel (HeapLayout)
open PortDeadlineWalk (Job Chain)
open PortIndexLoop (Entered)
open PortIndexPhysical (Resident)
open FiveScanIndex (extract depth)
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

def program (sender lane : Nat) (direct : Bool) : Cmd :=
  (PortIndexPacket.program sender direct ;;ₚ block (PortLaneSelect.resume lane)) ;;ₚ PortLaneUpdate.program

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

theorem state_same (l : HeapLayout d) {x y : Ctrl F P}
    (ids : ∀ i∈l.cells, y.index i=x.index i)
    (safe : ∀ i∈l.cells, x.index i=0 ∨ 100≤x.index i)
    (value : ∀ i≥100, y.value i=x.value i) : l.state y=l.state x := by
  apply l.state_same
  intro i hi
  have e := ids i hi
  obtain zero | h := safe i hi
  · simp [PortDeadlineMerge.cell,e,zero]
  · have no : x.index i≠0 := by omega
    have a := value _ h
    have b := value (x.index i+1) (by omega)
    simp [PortDeadlineMerge.cell,e,no,PortDeadlineMerge.key,a,b]
    
structure Done (x y : Ctrl F P) (l : HeapLayout d) (r : Route d) (t : FiveScanIndex.Tree Nat Nat)
    (f : Nat → Nat) (start k sender lane : Nat) (direct : Bool) : Prop where
  heap : l.state y=((l.state x).set r ((extract f k t).1.map
        (fun j => (PortIndexPacket.deadline x (x.index sender) j direct,x.index lane)))).1
  valid : (l.state y).Valid
  receiver : y.index (x.index lane+3)=(extract f k t).1.getD 0
  cursor : ∃ (a : Ctrl F P) (more : Nat), more≤4*depth t ∧ y.index 60=start+more ∧
        a.index 86=y.index (x.index lane+4) ∧
        Resident (start+more) f a.index (extract f k t).2 (a.index 86) ∧
        ∀ i≥100, i∉l.cells → i≠x.index lane+3 → i≠x.index lane+4 → y.index i=a.index i
  lower : ∀ i, 100≤i → i<start → i∉l.cells → i≠x.index lane+3 → i≠x.index lane+4 →
    y.index i=x.index i
  weights : ∀ i, i≠x.index lane → i≠x.index lane+1 → i≠7 → i≠8 → i≠9 → y.value i=x.value i
  field : y.field=x.field
  result : y.result=x.result

theorem run (sender lane : Nat) (direct : Bool) (l : HeapLayout d) (r : Route d)
    {t : FiveScanIndex.Tree Nat Nat} {start border stop k : Nat} {f : Nat → Nat} {js : List Job}
    (entered : Entered start k f t [] x) (good : FiveScanIndex.Good f t)
    (alloc : x.index 60=start) (top : x.index 93=x.index 87) (room : start+4*depth t≤x.index 87)
    (slo : 100≤sender) (shi : sender<start) (source : 100≤x.index sender)
    (rlo : 100≤lane) (rhi : lane<start)
    (well : l.Valid) (nodes : ∀ i∈l.cells, 100≤i ∧ i<border)
    (above : 100≤border) (span : border≤stop) (record : stop≤x.index lane)
    (inside : x.index lane+4<start)
    (leaf : x.index (x.index lane)=l.slot r)
    (path : Chain x border (x.index (x.index lane+1)) js)
    (descriptors : PortDeadlineSort.Sealed border stop (x.index (x.index lane+1)) js)
    (route : js.map PortDeadlineModel.Job.model=l.jobs r)
    (away : ∀ i∈l.cells, PortLaneState.Away (x.index lane) (x.index i))
    (valid : (l.state x).Valid)
    (unique : ∀ v, v≠r → ∀ w, (l.state x).at v=some w → w.2≠x.index lane) :
    ∃ y, Runs sc u (program sender lane direct) x y (80*depth t+28*d+42) ∧
      Done x y l r t f start k sender lane direct := by
  obtain ⟨a,ha,receipt,⟨more,cost,aa,tail⟩,score,frame,val,field,result⟩ :=
    PortIndexPacket.runWithFrame (sc:=sc) (u:=u) sender direct entered good alloc top room slo shi source
  let b := after sc a (PortLaneSelect.resume lane)
  have br : b.index 70=a.index lane ∧ ∀ i, i≠70 → b.index i=a.index i :=
    PortLaneSelect.resume_index (sc:=sc) (x:=a) rlo
  have keep (i : Nat) (lo : 100≤i) : b.index i=a.index i := br.2 i (by omega)
  have old (i : Nat) (lo : 100≤i) (hi : i<start) : b.index i=x.index i :=
    (keep i lo).trans (frame i lo hi)
  have active : b.index 70=x.index lane := br.1.trans (frame lane rlo rhi)
  have pkt : b.index 83=(extract f k t).1.getD 0 := (br.2 83 (by decide)).trans receipt
  have bvals : b.value=a.value := rfl
  have actual : l.state b=l.state x := state_same l
    (fun i hi => old i (nodes i hi).1 (by have := (nodes i hi).2; omega))
    (fun i hi => by
      obtain e | e | e := away i hi
      · exact .inl e
      · exact .inr (by rw [e]; omega)
      · exact .inr e.1) (fun i hi => (congrFun bvals i).trans (val i (by omega) (by omega)))
  have leafb : b.index (b.index 70)=l.slot r := by
    rw [active,old _ (by omega) (by omega),leaf]
  have parent : b.index (b.index 70+1)=x.index (x.index lane+1) := by
    rw [active,old _ (by omega) (by omega)]
  have chain : Chain b border (b.index (b.index 70+1)) js := by
    rw [parent]
    exact PortDeadlineSort.sealed_transport (fun i hb hs => (old i (by omega) (by omega)).symm)
      path descriptors
  have validHere : (l.state b).Valid := by rw [actual]; exact valid
  have localUnique : ∀ q, q≠r → ∀ w, (l.state b).at q=some w → w.2≠b.index 70 := by
    rw [actual,active]
    exact unique
  have localAway : ∀ i∈l.cells, PortLaneState.Away (b.index 70) (b.index i) := by
    intro i hi
    rw [active,old _ (nodes i hi).1 (by have := (nodes i hi).2; omega)]
    exact away i hi
  have localSealed : PortDeadlineSort.Sealed border stop (b.index (b.index 70+1)) js := by
    rw [parent]
    exact descriptors
  obtain ⟨y,hy,heap,ok,recv,curs,_,yf,yr,allot,_,ykeep,weight⟩ :=
    PortLaneUpdate.run (sc:=sc) (u:=u) (x:=b) l r well nodes above span
      (by rw [active]; exact record) leafb chain localSealed route localAway validHere localUnique
  have rc : y.index (x.index lane+3)=(extract f k t).1.getD 0 :=
    (congrArg (fun i => y.index (i+3)) active).symm.trans (recv.trans pkt)
  have ac : y.index 60=start+more := (allot.trans (br.2 60 (by decide))).trans aa
  have save : a.index 86=y.index (x.index lane+4) :=
    (br.2 86 (by decide)).symm.trans (curs.symm.trans (congrArg (fun i => y.index (i+4)) active))
  refine ⟨y,?_,⟨?_,ok,rc,⟨a,more,cost,ac,save,tail,?_⟩,?_,?_,yf.trans field,yr.trans result⟩⟩
  · unfold program
    have count : (80*depth t+16)+2+(28*d+24)=80*depth t+28*d+42 := by omega
    rw [←count]
    have bridge : Runs sc u (block (PortLaneSelect.resume lane)) a b 2 := straight _ _ _ _
    exact (ha.seq bridge).seq hy
  · rw [heap,actual,pkt,active]
    cases chosen : (extract f k t).1 with
    | none => simp [chosen]
    | some j =>
      have member : (extract f k t).1=some j := chosen
      have orig : j∈FiveScanIndex.items t := by
        have eq := (FiveScanIndex.popped f k good).2.1
        rw [chosen] at eq
        have m : j∈FiveScanIndex.remaining f k t := by
          cases candidates : FiveScanIndex.remaining f k t with
          | nil => simp [candidates] at eq
          | cons v vs =>
            have e : j=v := by simpa [candidates] using eq
            simp [candidates,e]
        exact (List.mem_filter.mp m).1
      have ge : 100≤j := (PortIndexPacket.stored_extract entered.cur orig).1
      have bv : PortIndexThreshold.limit b=PortIndexThreshold.limit a := by
        unfold PortIndexThreshold.limit; rw [bvals]
      simp [show j≠0 by omega,bv,score j member]
  · intro i hi outside h3 h4
    rw [←active] at h3 h4
    exact (ykeep i hi outside h3 h4).trans (keep i hi)
  · intro i hi hz outside h3 h4
    rw [←active] at h3 h4
    exact (ykeep i hi outside h3 h4).trans (old i hi hz)
  · intro i h0 h1 h7 h8 h9
    rw [←active] at h0 h1
    exact (weight i h0 h1 h7).trans ((congrFun bvals i).trans (val i h8 h9))

#print axioms run
end PortLaneAdvance
