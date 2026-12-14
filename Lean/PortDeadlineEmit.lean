import PortDeadlineRead
/-! The exact physical tape segment for one sorting extraction. It clears
the live minimum's leaf and appends the *actual* label tied to that key in
immutable storage, rather than a proof-supplied label. -/
namespace PortDeadlineEmit
open Lean.Grind PortChart ParityCode ParityMachine
open PortDeadlineWalk (Chain)
open PortDeadlineModel (HeapLayout)
open PortDeadlineTree (Route Tree)
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

def program : Cmd := PortDeadlineRead.take ;;ₚ block PortDeadlineRead.append

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

theorem appended (lo : 100≤x.index 85) :
    let y := after sc x PortDeadlineRead.append
    y.index 85=x.index 85+1 ∧ y.index (x.index 85)=x.index 92 ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result ∧
      (∀ i, i≠x.index 85 → i≠85 → y.index i=x.index i) := by
  have ne : (85:Nat)≠x.index 85 := by omega
  have diff := Ne.symm ne
  refine ⟨?_,?_,rfl,rfl,rfl,?_⟩
  all_goals try intro i a b
  all_goals simp_all [PortDeadlineRead.append,after,act,setI,put]

theorem extractWithOutside (hp : 100≤x.index (x.index 83)) (l : HeapLayout d) (p : Route d)
    {cutoff : Nat} {js : List PortDeadlineWalk.Job}
    (well : l.Valid) (above : ∀ i∈l.cells, 100≤i)
    (outOfTree : ∀ i∈l.cells, i<x.index 85)
    (outLarge : 100≤x.index 85)
    (leaf : x.index (x.index (x.index 83))=l.slot p)
    (below : l.slot p<cutoff) (sep : 100≤cutoff)
    (chain : Chain x cutoff (x.index (x.index (x.index 83)+1)) js)
    (path : js.map PortDeadlineModel.Job.model=l.jobs p) :
    ∃ y, Runs sc u program x y (28*d+14) ∧
      y.index 83=x.index 83 ∧ y.index 84=x.index 84 ∧
      y.index 85=x.index 85+1 ∧ y.index (x.index 85)=x.index (x.index (x.index 83)+2) ∧
      l.state y=((l.state x).set p none).1 ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result ∧
      (∀ i≥cutoff, i≠x.index 85 → y.index i=x.index i) ∧
      (∀ i<70, y.index i=x.index i) ∧
      (∀ i, 100≤i → i∉l.cells → i<x.index 85 → y.index i=x.index i) := by
  obtain ⟨a,run,tree,val,field,res,aroot,zero,ptr,label,archive,lowRegs,other⟩ :=
    PortDeadlineRead.takeRunWithOutside (sc:=sc) (u:=u) hp l p well above leaf below sep chain path
  let y := after sc a PortDeadlineRead.append
  have high : 100≤a.index 85 := by rwa [ptr]
  obtain ⟨next,emit,v,f,r,keep⟩ := appended (sc:=sc) (x:=a) high
  have stay (i : Nat) (mem : i∈l.cells) : y.index i=a.index i :=
    keep i (by rw [ptr];have := outOfTree i mem;omega) (by have := above i mem;omega)
  have v' : y.value=a.value := v
  have t : l.state y=l.state a := l.state_same (fun i m => by
    simp [PortDeadlineMerge.cell,PortDeadlineMerge.key,v',stay i m])
  refine ⟨y,run.seq (straight _ _ _ _),(keep 83 (by omega) (by decide)).trans aroot,
    (keep 84 (by omega) (by decide)).trans zero,next.trans (congrArg (·+1) ptr),?_,
    t.trans tree,v.trans val,f.trans field,r.trans res,?_,?_,?_⟩
  · rw [←ptr,emit,label]
  · intro i hi apart
    exact (keep i (by rwa [ptr]) (by omega)).trans (archive i hi)
 
  · intro i hi
    exact (keep i (by omega) (by omega)).trans (lowRegs i hi)
  · intro i hi ho before
    exact (keep i (by rw [ptr];omega) (by omega)).trans (other i hi ho)

theorem extractWithLow (hp : 100≤x.index (x.index 83)) (l : HeapLayout d) (p : Route d)
    {cutoff : Nat} {js : List PortDeadlineWalk.Job}
    (well : l.Valid) (above : ∀ i∈l.cells, 100≤i)
    (outOfTree : ∀ i∈l.cells, i<x.index 85)
    (outLarge : 100≤x.index 85)
    (leaf : x.index (x.index (x.index 83))=l.slot p)
    (below : l.slot p<cutoff) (sep : 100≤cutoff)
    (chain : Chain x cutoff (x.index (x.index (x.index 83)+1)) js)
    (path : js.map PortDeadlineModel.Job.model=l.jobs p) :
    ∃ y, Runs sc u program x y (28*d+14) ∧
      y.index 83=x.index 83 ∧ y.index 84=x.index 84 ∧
      y.index 85=x.index 85+1 ∧ y.index (x.index 85)=x.index (x.index (x.index 83)+2) ∧
      l.state y=((l.state x).set p none).1 ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result ∧
      (∀ i≥cutoff, i≠x.index 85 → y.index i=x.index i) ∧
      (∀ i<70, y.index i=x.index i) := by
  obtain ⟨z,r,rt,zero,ptr,emit,eq,v,f,a,ar,lo,_⟩ :=
    extractWithOutside (sc:=sc) (u:=u) hp l p well above outOfTree outLarge leaf below sep chain path
  exact ⟨z,r,rt,zero,ptr,emit,eq,v,f,a,ar,lo⟩

theorem extract (hp : 100≤x.index (x.index 83)) (l : HeapLayout d) (p : Route d)
    {cutoff : Nat} {js : List PortDeadlineWalk.Job}
    (well : l.Valid) (above : ∀ i∈l.cells, 100≤i)
    (outOfTree : ∀ i∈l.cells, i<x.index 85)
    (outLarge : 100≤x.index 85)
    (leaf : x.index (x.index (x.index 83))=l.slot p)
    (below : l.slot p<cutoff) (sep : 100≤cutoff)
    (chain : Chain x cutoff (x.index (x.index (x.index 83)+1)) js)
    (path : js.map PortDeadlineModel.Job.model=l.jobs p) :
    ∃ y, Runs sc u program x y (28*d+14) ∧
      y.index 83=x.index 83 ∧ y.index 84=x.index 84 ∧
      y.index 85=x.index 85+1 ∧ y.index (x.index 85)=x.index (x.index (x.index 83)+2) ∧
      l.state y=((l.state x).set p none).1 ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result ∧
      (∀ i≥cutoff, i≠x.index 85 → y.index i=x.index i) := by
  obtain ⟨z,r,rt,zero,ptr,emit,eq,v,f,a,ar,_⟩ :=
    extractWithLow (sc:=sc) (u:=u) hp l p well above outOfTree outLarge leaf below sep chain path
  exact ⟨z,r,rt,zero,ptr,emit,eq,v,f,a,ar⟩

#print axioms extract
end PortDeadlineEmit
