import PortDeadlineModel

/-! A root winner points at an actual key descriptor. Its index-tape
fields are leaf address, immutable ancestor descriptor and endpoint label.
After loading those fields the same fixed update clears that leaf. -/
namespace PortDeadlineRead
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Lean.Grind PortChart ParityCode ParityMachine
open PortDeadlineWalk (Chain)
open PortDeadlineModel (HeapLayout cand)

def root : List Atom := [.get 93 83]
def load : List Atom :=
  [.mov 94 93,.get 72 94,.inc 94,.get 70 94,.inc 94,.get 92 94,.lit 71 0]
def append : List Atom := [.save 85 92,.inc 85]
def take : Cmd := block root ;;ₚ block load ;;ₚ PortDeadlineUpdate.program

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

structure Loaded (x y : Ctrl F P) (p : Nat) : Prop where
  candidate : y.index 93=p
  leaf : y.index 72=x.index p
  parent : y.index 70=x.index (p+1)
  label : y.index 92=x.index (p+2)
  clear : y.index 71=0
  keep : ∀ i, 100≤i → y.index i=x.index i
  lowReg : ∀ i<70, y.index i=x.index i
  pointer : y.index 83=x.index 83 ∧ y.index 84=x.index 84 ∧ y.index 85=x.index 85
  values : y.value=x.value
  field : y.field=x.field
  result : y.result=x.result

theorem loaded (hi : 100≤x.index (x.index 83)) :
    Loaded x (after sc (after sc x root) load) (x.index (x.index 83)) := by
  let p := x.index (x.index 83)
  have high : 100≤p := hi
  let a := after sc x root
  have pa : a.index 93=p := by simp [a,root,after,act,setI,put,p]
  have no93 (i : Nat) (h : 100≤i) : i≠93 := by omega
  have ax (i : Nat) (h : 100≤i) : a.index i=x.index i := by
    simp [a,root,after,act,setI,put,no93 i h]
  have no (k i : Nat) (lo : i<100) : p+k≠i := by omega
  have no0 (i : Nat) (lo : i<100) : p≠i := by omega
  have pp : p+1+1=p+2 := by omega
  change Loaded x (after sc a load) p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,rfl,rfl,rfl⟩
  rotate_left 7
  · simp [load,a,root,after,act,setI,put]
  all_goals try intro i il 
  all_goals simp [load,after,act,setI,put,pa,pp,ax p high,
    ax (p+1) (by omega),ax (p+2) (by omega),
    no0 94 (by decide),no0 72 (by decide),no0 70 (by decide),
    no 1 94 (by decide),no 1 72 (by decide),no 1 70 (by decide),
    no 2 94 (by decide),no 2 72 (by decide),no 2 70 (by decide)]
  all_goals
    have n94 : i≠94 := by omega
    have n72 : i≠72 := by omega
    have n70 : i≠70 := by omega
    have n92 : i≠92 := by omega
    have n71 : i≠71 := by omega
    have n93 : i≠93 := by omega
    simp [a,root,after,act,setI,put,n94,n72,n70,n92,n71,n93]

theorem takeRunWithOutside (hp : 100≤x.index (x.index 83)) (l : HeapLayout d) (p : PortDeadlineTree.Route d)
    {cutoff : Nat} {js : List PortDeadlineWalk.Job}
    (well : l.Valid) (above : ∀ i∈l.cells, 100≤i)
    (leaf : x.index (x.index (x.index 83))=l.slot p)
    (below : l.slot p<cutoff) (sep : 100≤cutoff)
    (chain : Chain x cutoff (x.index (x.index (x.index 83)+1)) js)
    (path : js.map PortDeadlineModel.Job.model=l.jobs p) :
    ∃ y, Runs sc u take x y (28*d+12) ∧
      l.state y=((l.state x).set p none).1 ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result ∧
      y.index 83=x.index 83 ∧ y.index 84=x.index 84 ∧ y.index 85=x.index 85 ∧ y.index 92=x.index (x.index (x.index 83)+2) ∧
      (∀ i≥cutoff, y.index i=x.index i) ∧
      (∀ i<70, y.index i=x.index i) ∧
      (∀ i, 100≤i → i∉l.cells → y.index i=x.index i) := by
  let a := after sc x root
  let b := after sc a load
  have h : Loaded x b (x.index (x.index 83)) := loaded hp
  have cap := chain.agrees (fun i hi => (h.keep i (Nat.le_trans sep hi)).symm)
  rw [←h.parent] at cap
  have e : b.index 72=l.slot p := h.leaf.trans leaf
  obtain ⟨y,run,updated,v,f,r,keep,lowRegs,other⟩ := PortDeadlineModel.physicalWithOutside (sc:=sc) (u:=u)
    (x:=b) l p well above e (e.symm ▸ below) sep cap path
  have states : l.state b=l.state x := l.state_same (fun i hi => by
    simp [PortDeadlineMerge.cell,PortDeadlineMerge.key,h.values,h.keep i (above _ hi)])
  rw [states,h.clear] at updated
  change l.state y=((l.state x).set p none).1 at updated
  refine ⟨y,((straight sc u x root).seq ((straight sc u a load).seq run)).mono ?_,
    updated,v.trans h.values,f.trans h.field,r.trans h.result,
    (keep 83 (by decide) (.inl (by decide))).trans h.pointer.1,
    (keep 84 (by decide) (.inl (by decide))).trans h.pointer.2.1,
    (keep 85 (by decide) (.inl (by decide))).trans h.pointer.2.2,
    (keep 92 (by decide) (.inl (by decide))).trans h.label,
    fun i hi => (keep i (by omega) (.inr hi)).trans (h.keep i (by omega)),
    fun i hi => (lowRegs i (by omega)).trans (h.lowReg i hi),
    fun i hi ho => (other i (by omega) ho).trans (h.keep i hi)⟩
  simp [root,load]
  omega

theorem takeRunWithLow (hp : 100≤x.index (x.index 83)) (l : HeapLayout d) (p : PortDeadlineTree.Route d)
    {cutoff : Nat} {js : List PortDeadlineWalk.Job}
    (well : l.Valid) (above : ∀ i∈l.cells, 100≤i)
    (leaf : x.index (x.index (x.index 83))=l.slot p)
    (below : l.slot p<cutoff) (sep : 100≤cutoff)
    (chain : Chain x cutoff (x.index (x.index (x.index 83)+1)) js)
    (path : js.map PortDeadlineModel.Job.model=l.jobs p) :
    ∃ y, Runs sc u take x y (28*d+12) ∧
      l.state y=((l.state x).set p none).1 ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result ∧
      y.index 83=x.index 83 ∧ y.index 84=x.index 84 ∧ y.index 85=x.index 85 ∧ y.index 92=x.index (x.index (x.index 83)+2) ∧
      (∀ i≥cutoff, y.index i=x.index i) ∧
      (∀ i<70, y.index i=x.index i) := by
  obtain ⟨y,r,e,v,f,z,b1,b2,b3,b4,ar,lo,_⟩ :=
    takeRunWithOutside (sc:=sc) (u:=u) hp l p well above leaf below sep chain path
  exact ⟨y,r,e,v,f,z,b1,b2,b3,b4,ar,lo⟩

theorem takeRun (hp : 100≤x.index (x.index 83)) (l : HeapLayout d) (p : PortDeadlineTree.Route d)
    {cutoff : Nat} {js : List PortDeadlineWalk.Job}
    (well : l.Valid) (above : ∀ i∈l.cells, 100≤i)
    (leaf : x.index (x.index (x.index 83))=l.slot p)
    (below : l.slot p<cutoff) (sep : 100≤cutoff)
    (chain : Chain x cutoff (x.index (x.index (x.index 83)+1)) js)
    (path : js.map PortDeadlineModel.Job.model=l.jobs p) :
    ∃ y, Runs sc u take x y (28*d+12) ∧
      l.state y=((l.state x).set p none).1 ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result ∧
      y.index 83=x.index 83 ∧ y.index 84=x.index 84 ∧ y.index 85=x.index 85 ∧ y.index 92=x.index (x.index (x.index 83)+2) ∧
      (∀ i≥cutoff, y.index i=x.index i) := by
  obtain ⟨y,r,e,v,f,z,b1,b2,b3,b4,ar,_⟩ := takeRunWithLow (sc:=sc) (u:=u) hp l p well above leaf below sep chain path
  exact ⟨y,r,e,v,f,z,b1,b2,b3,b4,ar⟩

#print axioms takeRun
end PortDeadlineRead
