import PortDeadlineUpdate

/-! The live controller and complete-tree model use the same upward
repair. No property of the unmodified winner cache is assumed; validity
is used only when concluding that the new root answers a minimum query. -/
namespace PortDeadlineModel
open Lean.Grind PortDeadlineTree PortDeadlineMerge PortDeadlineWalk PortDeadlineUpdate
open PortChart ParityCode
open ParityPrice (Lex)
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false

inductive HeapLayout : Nat → Type where
  | leaf (address : Nat) : HeapLayout 0
  | fork (address : Nat) (left right : HeapLayout d) : HeapLayout (d+1)

def HeapLayout.root : HeapLayout d → Nat
  | .leaf a | .fork a _ _ => a

def HeapLayout.cells : HeapLayout d → List Nat
  | .leaf a => [a]
  | .fork a l r => a :: (l.cells ++ r.cells)

theorem HeapLayout.root_mem (l : HeapLayout d) : l.root ∈ l.cells := by
  cases l <;> simp [HeapLayout.root,HeapLayout.cells]

def HeapLayout.slot : HeapLayout d → Route d → Nat
  | .leaf a,.here => a
  | .fork _ l _,.left p => l.slot p
  | .fork _ _ r,.right p => r.slot p

theorem HeapLayout.slot_mem (l : HeapLayout d) (p : Route d) : l.slot p ∈ l.cells := by
  induction l with
  | leaf => cases p; simp [HeapLayout.slot,HeapLayout.cells]
  | fork a l r il ir =>
    cases p
    · simp [HeapLayout.slot,HeapLayout.cells,il]
    · simp [HeapLayout.slot,HeapLayout.cells,ir]

def HeapLayout.jobs : HeapLayout d → Route d → List Job
  | .leaf _,.here => []
  | .fork a l r,.left p => l.jobs p ++ [⟨a,l.root,r.root,0⟩]
  | .fork a l r,.right p => r.jobs p ++ [⟨a,l.root,r.root,0⟩]

theorem HeapLayout.job_count (l : HeapLayout d) (p : Route d) : (l.jobs p).length=d := by
  induction l with
  | leaf => cases p; rfl
  | fork a l r il ir => cases p <;> simp [HeapLayout.jobs,il,ir]

theorem HeapLayout.job_dest (l : HeapLayout d) (p : Route d) {j : Job}
    (h : j ∈ l.jobs p) : j.dst ∈ l.cells := by
  induction l with
  | leaf => cases p; simp [HeapLayout.jobs] at h
  | fork a l r il ir =>
    cases p with
    | left p =>
      simp only [HeapLayout.jobs,List.mem_append,List.mem_singleton] at h
      obtain h | rfl := h
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (il p h))
      · exact List.mem_cons_self
    | right p =>
      simp only [HeapLayout.jobs,List.mem_append,List.mem_singleton] at h
      obtain h | rfl := h
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ir p h))
      · exact List.mem_cons_self

def HeapLayout.Valid : HeapLayout d → Prop
  | .leaf _ => True
  | .fork a l r => l.Valid ∧ r.Valid ∧ a∉l.cells ∧ a∉r.cells ∧
      ∀ x∈l.cells, x∉r.cells

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P]

def HeapLayout.state (x : Ctrl F P) : HeapLayout d → Tree (Lex P) d
  | .leaf a => .leaf (cell x a)
  | .fork a l r => .fork (cell x a) (l.state x) (r.state x)

theorem HeapLayout.state_best (l : HeapLayout d) (x : Ctrl F P) : (l.state x).best=cell x l.root := by
  cases l <;> rfl

theorem HeapLayout.state_same (l : HeapLayout d) {a b : Ctrl F P}
    (unchanged : ∀ i ∈ l.cells, cell a i=cell b i) : l.state a=l.state b := by
  induction l with
  | leaf i => simpa [HeapLayout.state,HeapLayout.cells] using unchanged i (by simp [HeapLayout.cells])
  | fork i l r il ir =>
    have hv := unchanged i (by exact List.mem_cons_self)
    have hl := il (fun j h => unchanged j (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
    have hr := ir (fun j h => unchanged j (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
    rw [HeapLayout.state,HeapLayout.state,hv,hl,hr]

def cand (x : Ctrl F P) (c : Nat) : Option (Entry (Lex P)) :=
  if c=0 then none else some (PortDeadlineMerge.key x c,c)

theorem cell_cand (x : Ctrl F P) (i : Nat) : cell x i=cand x (x.index i) := rfl

theorem cell_write (x : Ctrl F P) (i c j : Nat) :
    cell (setI x i c) j=if j=i then cand x c else cell x j := by
  by_cases eq : j=i <;> simp [cell,PortChart.setI,ParityMachine.put,eq,cand,PortDeadlineMerge.key]

theorem recand (x : Ctrl F P) (a b : Nat) :
    cand x (PortDeadlineMerge.id (choose (cell x a) (cell x b))) = choose (cell x a) (cell x b) := by
  have fixed (i : Nat) : cand x (PortDeadlineMerge.id (cell x i)) = cell x i := by
    unfold cell
    split <;> simp_all [PortDeadlineMerge.id,cand]
  cases h : choose (cell x a) (cell x b) with
  | none => rfl
  | some v =>
    obtain e | e := choose_mem h
    · rw [←e]; exact fixed a
    · rw [←e]; exact fixed b

theorem merge_cell (x : Ctrl F P) (j : Job) (i : Nat) :
    cell ({x with index := update x j}) i =
      if i=j.dst then choose (cell x j.left) (cell x j.right) else cell x i := by
  have eq : {x with index := update x j}=setI x j.dst (PortDeadlineMerge.id (choose (cell x j.left) (cell x j.right))) := rfl
  rw [eq,cell_write,recand]

theorem replay_local (x : Ctrl F P) (js : List Job) (i : Nat)
    (only : ∀ j∈js, i≠j.dst) : cell (replay x js) i=cell x i := by
  induction js generalizing x with
  | nil => rfl
  | cons j js ih =>
    rw [replay,ih _ (fun k m => only k (List.mem_cons_of_mem _ m)),merge_cell,ite_eq_right (only j List.mem_cons_self)]

theorem replay_append (x : Ctrl F P) (a b : List Job) :
    replay x (a++b)=replay (replay x a) b := by
  induction a generalizing x <;> simp_all [replay]

theorem replay_set (l : HeapLayout d) (p : Route d) (x : Ctrl F P) (c : Nat) (well : l.Valid) :
    l.state (replay (setI x (l.slot p) c) (l.jobs p)) = ((l.state x).set p (cand x c)).1 := by
  induction l with
  | leaf a =>
    cases p
    simp [HeapLayout.state,HeapLayout.slot,HeapLayout.jobs,replay,Tree.set,cell_write]
  | fork a l r il ir =>
    obtain ⟨wl,wr,na,nb,cross⟩ := well
    cases p with
    | left p =>
      let y := replay (setI x (l.slot p) c) (l.jobs p)
      have lh : l.state y=((l.state x).set p (cand x c)).1 := il p wl
      have rh : r.state y=r.state x := r.state_same (fun i m => by
        change cell (replay _ _) i=cell x i
        have jj : ∀ j ∈ l.jobs p, i≠j.dst := by
          intro j jm eq
          rw [eq] at m
          exact cross _ (l.job_dest p jm) m
        have ne : i≠l.slot p := by
          intro eq
          rw [eq] at m
          exact cross _ (l.slot_mem p) m
        rw [replay_local _ _ _ jj,cell_write,ite_eq_right ne])
      have left' : l.state ({y with index := update y ⟨a,l.root,r.root,0⟩}) = l.state y :=
        l.state_same (fun i h => by
          have ne : i≠a := fun e => na (e ▸ h)
          rw [merge_cell,ite_eq_right ne])
      have right' : r.state ({y with index := update y ⟨a,l.root,r.root,0⟩}) = r.state y :=
        r.state_same (fun i h => by
          have ne : i≠a := fun e => nb (e ▸ h)
          rw [merge_cell,ite_eq_right ne])
      simp only [HeapLayout.jobs,HeapLayout.slot,replay_append,replay]
      change (HeapLayout.fork a l r).state ({y with index := update y ⟨a,l.root,r.root,0⟩})=_
      rw [HeapLayout.state,merge_cell,ite_eq_left rfl,left',right',←l.state_best y,←r.state_best y,lh,rh]
      rfl
    | right p =>
      let y := replay (setI x (r.slot p) c) (r.jobs p)
      have rh : r.state y=((r.state x).set p (cand x c)).1 := ir p wr
      have lh : l.state y=l.state x := l.state_same (fun i m => by
        change cell (replay _ _) i=cell x i
        have jj : ∀ j ∈ r.jobs p, i≠j.dst := by
          intro j jm eq
          apply cross _ m
          rw [eq]
          exact r.job_dest p jm
        have ne : i≠r.slot p := by
          intro eq
          apply cross _ m
          rw [eq]
          exact r.slot_mem p
        rw [replay_local _ _ _ jj,cell_write,ite_eq_right ne])
      have left' : l.state ({y with index := update y ⟨a,l.root,r.root,0⟩}) = l.state y :=
        l.state_same (fun i h => by
          have ne : i≠a := fun e => na (e ▸ h)
          rw [merge_cell,ite_eq_right ne])
      have right' : r.state ({y with index := update y ⟨a,l.root,r.root,0⟩}) = r.state y :=
        r.state_same (fun i h => by
          have ne : i≠a := fun e => nb (e ▸ h)
          rw [merge_cell,ite_eq_right ne])
      simp only [HeapLayout.jobs,HeapLayout.slot,replay_append,replay]
      change (HeapLayout.fork a l r).state ({y with index := update y ⟨a,l.root,r.root,0⟩})=_
      rw [HeapLayout.state,merge_cell,ite_eq_left rfl,left',right',←l.state_best y,←r.state_best y,lh,rh]
      rfl


def Job.model (j : Job) : Job := {j with next := 0}

theorem replay_model (x : Ctrl F P) (js : List Job) :
    replay x (js.map Job.model)=replay x js := by
  induction js generalizing x with
  | nil => rfl
  | cons j js ih => exact ih _

theorem replay_identity (x : Ctrl F P) (js : List Job) (i : Nat)
    (apart : ∀ j∈js, i≠j.dst) : (replay x js).index i=x.index i := by
  induction js generalizing x with
  | nil => rfl
  | cons j js ih =>
    rw [replay,ih _ (fun t h => apart t (List.mem_cons_of_mem _ h))]
    simp [update,apart j List.mem_cons_self]

theorem Chain.dests {x : Ctrl F P} {cutoff entry : Nat} {js : List Job}
    (r : Chain x cutoff entry js) : ∀ j∈js, 100≤j.dst ∧ j.dst<cutoff := by
  induction js generalizing entry with
  | nil => simp
  | cons j js ih =>
    obtain ⟨_,_,lo,hi,_,_,rs⟩ := r
    intro i ii
    obtain eq | mem := List.mem_cons.mp ii
    · exact eq ▸ ⟨lo,hi⟩
    · exact ih rs i mem

theorem physicalWithOutside {sc : Scalars P} {u : Input F P} {x : Ctrl F P}
    (l : HeapLayout d) (p : Route d) {cutoff : Nat} {js : List Job}
    (well : l.Valid) (above : ∀ i∈l.cells, 100≤i)
    (leafAddr : x.index 72=l.slot p) (leafBelow : x.index 72<cutoff)
    (sep : 100≤cutoff) (actual : Chain x cutoff (x.index 70) js)
    (parentPath : js.map Job.model=l.jobs p) :
    ∃ y, Runs sc u PortDeadlineUpdate.program x y (28*d+4) ∧
      l.state y=((l.state x).set p (cand x (x.index 71))).1 ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result ∧
      (∀ i, 82<i → (i<100 ∨ cutoff≤i) → y.index i=x.index i) ∧
      (∀ i<73, y.index i=x.index i) ∧
      (∀ i, 82<i → i∉l.cells → y.index i=x.index i) := by
  have low : 100≤x.index 72 := leafAddr ▸ above _ (l.slot_mem p)
  obtain ⟨y,h,_,val,field,res,out,lowRegs⟩ :=
    PortDeadlineUpdate.runsWithFrame (sc:=sc) (u:=u) sep low leafBelow actual
  have count := l.job_count p
  rw [←parentPath,List.length_map] at count
  rw [count] at h
  refine ⟨y,h,?_,val,field,res,?_,lowRegs,?_⟩
  rotate_left
  · intro i hi away
    have ne (j : Job) (mem : j∈js) : i≠j.dst := by
      have := Chain.dests actual j mem
      omega
    have lf : i≠x.index 72 := by omega
    rw [out i hi,replay_identity _ _ _ ne]
    simp [setI,ParityMachine.put,lf]
  · intro i hi outside
    have lf : i≠x.index 72 := by
      rw [leafAddr]
      intro e
      apply outside;rw [e];exact l.slot_mem p
    have ne (j : Job) (m : j∈js) : i≠j.dst := by
      have h : Job.model j ∈ l.jobs p := parentPath ▸ List.mem_map_of_mem m
      have v : j.dst∈l.cells := by simpa [Job.model] using l.job_dest p (j:=Job.model j) h
      intro e
      apply outside;rw [e];exact v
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

theorem physicalWithLow {sc : Scalars P} {u : Input F P} {x : Ctrl F P}
    (l : HeapLayout d) (p : Route d) {cutoff : Nat} {js : List Job}
    (well : l.Valid) (above : ∀ i∈l.cells, 100≤i)
    (leafAddr : x.index 72=l.slot p) (leafBelow : x.index 72<cutoff)
    (sep : 100≤cutoff) (actual : Chain x cutoff (x.index 70) js)
    (parentPath : js.map Job.model=l.jobs p) :
    ∃ y, Runs sc u PortDeadlineUpdate.program x y (28*d+4) ∧
      l.state y=((l.state x).set p (cand x (x.index 71))).1 ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result ∧
      (∀ i, 82<i → (i<100 ∨ cutoff≤i) → y.index i=x.index i) ∧
      (∀ i<73, y.index i=x.index i) := by
  obtain ⟨z,run,e,v,f,r,keep,low,_⟩ :=
    physicalWithOutside (sc:=sc) (u:=u) l p well above leafAddr leafBelow sep actual parentPath
  exact ⟨z,run,e,v,f,r,keep,low⟩

theorem physical {sc : Scalars P} {u : Input F P} {x : Ctrl F P}
    (l : HeapLayout d) (p : Route d) {cutoff : Nat} {js : List Job}
    (well : l.Valid) (above : ∀ i∈l.cells, 100≤i)
    (leafAddr : x.index 72=l.slot p) (leafBelow : x.index 72<cutoff)
    (sep : 100≤cutoff) (actual : Chain x cutoff (x.index 70) js)
    (parentPath : js.map Job.model=l.jobs p) :
    ∃ y, Runs sc u PortDeadlineUpdate.program x y (28*d+4) ∧
      l.state y=((l.state x).set p (cand x (x.index 71))).1 ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result ∧
      (∀ i, 82<i → (i<100 ∨ cutoff≤i) → y.index i=x.index i) := by
  obtain ⟨z,run,e,v,f,r,keep,_⟩ :=
    physicalWithLow (sc:=sc) (u:=u) l p well above leafAddr leafBelow sep actual parentPath
  exact ⟨z,run,e,v,f,r,keep⟩

theorem physical_min {sc : Scalars P} {u : Input F P} {x : Ctrl F P}
    (l : HeapLayout d) (p : Route d) {cutoff : Nat} {js : List Job}
    (well : l.Valid) (above : ∀ i∈l.cells, 100≤i)
    (leafAddr : x.index 72=l.slot p) (leafBelow : x.index 72<cutoff)
    (sep : 100≤cutoff) (actual : Chain x cutoff (x.index 70) js)
    (parentPath : js.map Job.model=l.jobs p) (inv : (l.state x).Prepared p) :
    ∃ y, Runs sc u PortDeadlineUpdate.program x y (28*d+4) ∧
      ∀ v, cell y l.root=some v →
        (∃ q, (l.state y).at q=some v) ∧
        ∀ q w, (l.state y).at q=some w → v.1≤w.1 := by
  obtain ⟨y,run,logical,_,_,_,_⟩ :=
    physical (sc:=sc) (u:=u) l p well above leafAddr leafBelow sep actual parentPath
  have valid : (l.state y).Valid := logical ▸ ((l.state x).repair_valid p _ inv)
  refine ⟨y,run,?_⟩
  intro v found
  rw [←l.state_best y] at found
  refine ⟨(l.state y).best_present valid found,?_⟩
  intro q w h
  obtain ⟨v',eq,le⟩ := (l.state y).best_good valid q h
  rw [found,Option.some.injEq] at eq
  exact eq ▸ le

#print axioms physical
#print axioms physical_min
#print axioms replay_set
end PortDeadlineModel
