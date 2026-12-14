import PortLaneState
import PortLanePublish

/-! One real controller action stores the advanced cursor, installs or
removes that lane's candidate, and repairs only its tournament path. -/
namespace PortLaneUpdate
open Lean.Grind PortChart ParityCode ParityMachine ParityPrice PortDeadlineTree
open PortDeadlineModel (HeapLayout cand)
open PortDeadlineWalk (Job Chain)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

def program : Cmd := PortLanePublish.program

theorem runWithFrame (l : HeapLayout d) (r : Route d) {cutoff stop : Nat} {js : List Job}
    (well : l.Valid) (nodes : ∀ i∈l.cells, 100≤i ∧ i<cutoff)
    (above : 100≤cutoff) (hspan : cutoff≤stop) (record : stop≤x.index 70)
    (leaf : x.index (x.index 70)=l.slot r)
    (path : Chain x cutoff (x.index (x.index 70+1)) js)
    (sealed : PortDeadlineSort.Sealed cutoff stop (x.index (x.index 70+1)) js)
    (route : js.map PortDeadlineModel.Job.model=l.jobs r)
    (away : ∀ i∈l.cells, PortLaneState.Away (x.index 70) (x.index i))
    (valid : (l.state x).Valid)
    (unique : ∀ t, t≠r → ∀ v, (l.state x).at t=some v → v.2≠x.index 70) :
    ∃ y, Runs sc u program x y (28*d+24) ∧
      l.state y=((l.state x).set r
        (if x.index 83=0 then none else some (PortIndexThreshold.limit x,x.index 70))).1 ∧
      (l.state y).Valid ∧
      y.index (x.index 70+3)=x.index 83 ∧ y.index (x.index 70+4)=x.index 86 ∧
      PortDeadlineMerge.key y (x.index 70)=PortIndexThreshold.limit x ∧
      y.field=x.field ∧ y.result=x.result ∧ y.index 60=x.index 60 ∧ y.index 86=x.index 86 ∧
      (∀ i≥100, i∉l.cells → i≠x.index 70+3 → i≠x.index 70+4 → y.index i=x.index i) ∧
      (∀ i, i≠x.index 70 → i≠x.index 70+1 → i≠7 → y.value i=x.value i) ∧
      (∀ i<65, y.index i=x.index i) ∧ y.index 87=x.index 87 := by
  let q := x.index 70
  have lo : 100≤q := by omega
  obtain ⟨a,ha,st⟩ := PortLaneStamp.run (x:=x) (sc:=sc) (u:=u) lo
  have aq : a.index 70=q := st.index _ (by omega) (by omega) (by decide)
  have ar : a.index 83=x.index 83 := st.index _ (by omega) (by omega) (by decide)
  let b := after sc a PortLanePublish.prepare
  have ab : PortLanePublish.Prepared a b := PortLanePublish.prepared (by rw [aq]; exact lo)
  obtain ⟨c,hc,ptr,ch,cv,cf,cr⟩ := PortLanePublish.hideRun (sc:=sc) (u:=u) ab.zero
  have low : ∀ i≥100, c.index i=a.index i := fun i hi =>
    (ch i (by omega)).trans (ab.keep i hi)
  have bounded : ∀ i, 100≤i → i<cutoff → c.index i=x.index i := by
    intro i il ih
    rw [low i il]
    exact st.index _ (by omega) (by omega) (by simp; omega)
  have cleaf : c.index 72=l.slot r := by
    rw [ch 72 (by decide),ab.leaf,aq]
    exact (st.index _ (by omega) (by omega) (by simp; omega)).trans leaf
  have cparent : c.index 70=x.index (q+1) := by
    rw [ch 70 (by decide),ab.parent,aq]
    exact st.index _ (by omega) (by omega) (by simp; omega)
  have desc : PortDeadlineSort.Same cutoff stop x c := by
    intro i il ih
    rw [low i (by omega)]
    exact (st.index _ (by omega) (by omega) (by simp; omega)).symm
  have cpath : Chain c cutoff (c.index 70) js := cparent ▸
    PortDeadlineSort.sealed_transport desc path sealed
  have values : c.value=a.value := cv.trans ab.val
  have same : ∀ i∈l.cells, c.index i=x.index i ∧ PortLaneState.Away q (x.index i) :=
    fun i hi => ⟨bounded i (nodes i hi).1 (nodes i hi).2,away i hi⟩
  have ckey : PortDeadlineMerge.key c q=PortIndexThreshold.limit x := by
    unfold PortDeadlineMerge.key
    rw [values]
    exact st.due
  have cptr : c.index 71=(if x.index 83=0 then 0 else q) := by
    rw [ptr,ab.pointer,aq,ab.receiver,ar]
  have cvalue i (h : i≠q) (k : i≠q+1) (j : i≠7) : c.value i=x.value i :=
    (congrFun values i).trans (st.value i h k j)
  have prepare : (l.state c).Prepared r :=
    PortLaneState.ready l x c q lo same cvalue r valid unique
  obtain ⟨y,hy,heap,yv,yf,yr,hregs,lregs,frame⟩ :=
    PortDeadlineModel.physicalWithOutside (sc:=sc) (u:=u) l r well
      (fun i hi => (nodes i hi).1) cleaf (cleaf ▸ (nodes _ (l.slot_mem r)).2)
      above cpath route
  have candidate : cand c (c.index 71)=
      if x.index 83=0 then none else some (PortIndexThreshold.limit x,q) := by
    by_cases h : x.index 83=0
    · simp [cand,cptr,h]
    · simp [cand,cptr,h,show q≠0 by omega,ckey]
  have unchanged : ∀ t, t≠r → ∀ k, (l.state x).at t=some k →
      PortLaneState.rekey q (PortDeadlineMerge.key c q) k=k :=
    fun t h k ks => ite_eq_right (unique t h k ks)
  have hidx i (hi : 100≤i) (out : i∉l.cells) : y.index i=a.index i :=
    (frame i (by omega) out).trans (low i hi)
  have recoverAddr (j : Nat) : q+j∉l.cells := by
    intro yes
    have := (nodes _ yes).2
    omega
  refine ⟨y,?_,?_,heap ▸ ((l.state c).repair_valid r _ prepare),
    (hidx _ (by omega) (recoverAddr 3)).trans st.receiver,
    (hidx _ (by omega) (recoverAddr 4)).trans st.tail,?_,
    yf.trans (cf.trans (ab.field.trans st.field)),yr.trans (cr.trans (ab.result.trans st.result)),?_,?_,?_,?_,?_,?_⟩
  · have cost : 12+6+2+(28*d+4)=28*d+24 := by omega
    rw [←cost]
    unfold program PortLanePublish.program
    exact ((ha.seq (straight sc u a PortLanePublish.prepare)).seq hc).seq hy
  · rw [heap,candidate,PortLaneState.rekey_state l x c q lo same cvalue]
    exact PortLaneRekey.set_eq _ valid _ _ unchanged _
  · unfold PortDeadlineMerge.key; rw [yv]; exact ckey
  · rw [lregs 60 (by decide),ch 60 (by decide)]
    have e : b.index 60=a.index 60 := by
      unfold b; simp [PortLanePublish.prepare,after,act,setI,put]
    rw [e]
    exact st.index _ (by omega) (by omega) (by decide)
  · rw [hregs 86 (by decide) (.inl (by decide)),ch 86 (by decide)]
    have e : b.index 86=a.index 86 := by
      unfold b; simp [PortLanePublish.prepare,after,act,setI,put]
    rw [e]
    exact st.index _ (by omega) (by omega) (by decide)
  · intro i hi out a3 a4
    exact (hidx i hi out).trans (st.index i a3 a4 (by simp; omega))
  · intro i h k j
    exact (congrFun yv i).trans (cvalue i h k j)

  · intro i hi
    rw [lregs i (by omega),ch i (by omega),ab.keepSmall i hi]
    exact st.index i (by omega) (by omega) (by simp;omega)
  · rw [hregs 87 (by decide) (.inl (by decide)),ch 87 (by decide)]
    have e : b.index 87=a.index 87 := by
      unfold b; simp [PortLanePublish.prepare,after,act,setI,put]
    rw [e]
    exact st.index _ (by omega) (by omega) (by decide)

theorem run (l : HeapLayout d) (r : Route d) {cutoff stop : Nat} {js : List Job}
    (well : l.Valid) (nodes : ∀ i∈l.cells, 100≤i ∧ i<cutoff)
    (above : 100≤cutoff) (hspan : cutoff≤stop) (record : stop≤x.index 70)
    (leaf : x.index (x.index 70)=l.slot r)
    (path : Chain x cutoff (x.index (x.index 70+1)) js)
    (sealed : PortDeadlineSort.Sealed cutoff stop (x.index (x.index 70+1)) js)
    (route : js.map PortDeadlineModel.Job.model=l.jobs r)
    (away : ∀ i∈l.cells, PortLaneState.Away (x.index 70) (x.index i))
    (valid : (l.state x).Valid)
    (unique : ∀ t, t≠r → ∀ v, (l.state x).at t=some v → v.2≠x.index 70) :
    ∃ y, Runs sc u program x y (28*d+24) ∧
      l.state y=((l.state x).set r
        (if x.index 83=0 then none else some (PortIndexThreshold.limit x,x.index 70))).1 ∧
      (l.state y).Valid ∧
      y.index (x.index 70+3)=x.index 83 ∧ y.index (x.index 70+4)=x.index 86 ∧
      PortDeadlineMerge.key y (x.index 70)=PortIndexThreshold.limit x ∧
      y.field=x.field ∧ y.result=x.result ∧ y.index 60=x.index 60 ∧ y.index 86=x.index 86 ∧
      (∀ i≥100, i∉l.cells → i≠x.index 70+3 → i≠x.index 70+4 → y.index i=x.index i) ∧
      (∀ i, i≠x.index 70 → i≠x.index 70+1 → i≠7 → y.value i=x.value i) := by
  obtain ⟨y,h,a,b,c,e,f,g,j,k,m,t,v,_,_⟩ :=
    runWithFrame (sc:=sc) (u:=u) l r well nodes above hspan record leaf path sealed route away valid unique
  exact ⟨y,h,a,b,c,e,f,g,j,k,m,t,v⟩

#print axioms runWithFrame
#print axioms run
end PortLaneUpdate
