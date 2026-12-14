import PortDeadlineEmit
import PortDeadlineOrder

/-! Fixed tournament sort, with all labels, keys and parent links supplied
by a resident index/value-tape structure. The command has no sorting oracle:
each iteration reads one cached root, removes that leaf, and emits its label
to an index array. The theorem proves the exact stream and cost. -/
namespace PortDeadlineSort
open Lean.Grind PortChart ParityCode ParityMachine
open PortDeadlineWalk (Job words Chain)
open PortDeadlineModel (HeapLayout)
open PortDeadlineTree (Entry Route Tree)
open PortDeadlineOrder (Stream)
open ParityPrice (Lex)
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

def prep : List Atom := [.lit 84 0,.get 93 83]
def step : Cmd := PortDeadlineEmit.program ;;ₚ block PortDeadlineRead.root
def loop : Cmd := PortChart.loop (.le 93 84) step
def program : Cmd := block prep ;;ₚ loop

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P]

def Sealed (cutoff stop : Nat) : Nat → List Job → Prop
  | _, [] => True
  | i, j::js => cutoff≤i ∧ i+3<stop ∧ Sealed cutoff stop j.next js

def Same (cutoff stop : Nat) (x y : Ctrl F P) : Prop :=
  ∀ i, cutoff≤i → i<stop → x.index i=y.index i

theorem sealed_words {cutoff stop : Nat} {x y : Ctrl F P}
    (same : Same cutoff stop x y) {p : Nat} (lo : cutoff≤p) (hi : p+3<stop) :
    words x p=words y p := by
  unfold words
  rw [same _ lo (by omega),same _ (by omega) (by omega),
    same _ (by omega) (by omega),same _ (by omega) hi]

theorem sealed_transport {cutoff stop : Nat} {x y : Ctrl F P}
    (same : Same cutoff stop x y) {p : Nat} {js : List Job}
    (h : Chain x cutoff p js) (w : Sealed cutoff stop p js) : Chain y cutoff p js := by
  induction js generalizing p with
  | nil => exact h
  | cons j js ih =>
    obtain ⟨l,eq,dl,dh,rl,rh,tail⟩ := h
    obtain ⟨pl,ph,r⟩ := w
    exact ⟨l,(sealed_words same pl ph).symm.trans eq,dl,dh,rl,rh,ih tail r⟩

structure Map (l : HeapLayout d) (cutoff stop : Nat) (x : Ctrl F P) : Prop where
  well : l.Valid
  root : x.index 83=l.root
  lo : 100≤cutoff
  nodes : ∀ i ∈ l.cells, 100≤i ∧ i<cutoff
  out : stop≤x.index 85
  split : cutoff≤stop
  tree : (l.state x).Valid
  desc : ∀ (p : Route d) (v : Entry (Lex P)), (l.state x).at p=some v →
    cutoff≤v.2 ∧ v.2+2<stop ∧ x.index v.2=l.slot p ∧
    ∃ js, Chain x cutoff (x.index (v.2+1)) js ∧
      Sealed cutoff stop (x.index (v.2+1)) js ∧ js.map PortDeadlineModel.Job.model=l.jobs p

def Ready (l : HeapLayout d) (x : Ctrl F P) :=
  x.index 84=0 ∧ x.index 93=x.index l.root

variable {sc : Scalars P} {u : Input F P} {x : Ctrl F P} {cutoff stop : Nat}
  {l : HeapLayout d}

theorem load_state (sc : Scalars P) (x : Ctrl F P) (l : HeapLayout d) (r : x.index 83=l.root) :
    let y := after sc x PortDeadlineRead.root
    y.index 93=x.index l.root ∧ y.index 84=x.index 84 ∧ y.index 83=l.root ∧
      y.index 85=x.index 85 ∧ y.value=x.value ∧ y.field=x.field ∧ y.result=x.result ∧
      ∀ i≥100, y.index i=x.index i := by
  refine ⟨?_,?_,?_,?_,rfl,rfl,rfl,?_⟩
  all_goals try intro i hi
  all_goals simp [PortDeadlineRead.root,after,act,setI,put,r]
  all_goals have ne : i≠93 := by omega
  all_goals simp [ne]

theorem checkedRoot {e : Entry (Lex P)} (found : (l.state x).best=some e) :
    x.index l.root=e.2 := by
  rw [l.state_best] at found
  unfold PortDeadlineMerge.cell at found
  split at found
  · contradiction
  · exact congrArg Prod.snd (Option.some.inj found)

theorem root_absent (z : x.index l.root=0) : (l.state x).best=none := by
  simp [l.state_best,PortDeadlineMerge.cell,z]

theorem stage (map : Map l cutoff stop x) (ready : Ready l x)
    {e : Entry (Lex P)} (found : (l.state x).best=some e)
    {p : Route d} (picked : (l.state x).at p=some e) :
    ∃ y, Runs sc u step x y (28*d+15) ∧
      Map l cutoff stop y ∧ Ready l y ∧
      l.state y=((l.state x).set p none).1 ∧ Same cutoff stop x y ∧
      y.index 85=x.index 85+1 ∧ y.index (x.index 85)=x.index (e.2+2) ∧
      (∀ i, stop≤i → i<x.index 85 → y.index i=x.index i) ∧
      (∀ i<70, y.index i=x.index i) ∧
      (∀ i, 100≤i → i∉l.cells → i<x.index 85 → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  have rq := checkedRoot found
  have rr : x.index (x.index 83)=e.2 := by rw [map.root,rq]
  obtain ⟨lo,hi,located,js,h,c,paths⟩ := map.desc p e picked
  have base : 100≤x.index (x.index 83) := by rw [rr]; have := map.lo;omega
  obtain ⟨a,run,reg,zero,next,label,tree,v,f,r,archive,lowRegs,others⟩ :=
    PortDeadlineEmit.extractWithOutside (sc:=sc) (u:=u) base l p map.well
      (fun i m => (map.nodes i m).1)
      (fun i m => by have := (map.nodes i m).2; have := map.split;have := map.out;omega)
      (by have := map.lo;have := map.split;have := map.out;omega)
      (by rw [rr,located]) (map.nodes _ (l.slot_mem p)).2 map.lo (by rwa [rr]) paths
  let y := after sc a PortDeadlineRead.root
  obtain ⟨top,z,reg',ptr,vy,vf,vr,solid⟩ := load_state sc a l (reg.trans map.root)
  have s (i : Nat) (lo : cutoff≤i) (hi : i<x.index 85) : y.index i=x.index i :=
    (solid i (by have := map.lo;omega)).trans (archive i lo (by omega))
  have same : Same cutoff stop x y := fun i lo hi => (s i lo (by have := map.out;omega)).symm
  have ts : l.state y=l.state a := l.state_same (fun i h => by
    have vv : y.value=a.value := vy
    have hh : y.index i=a.index i := solid i (map.nodes _ h).1
    simp [PortDeadlineMerge.cell,PortDeadlineMerge.key,vv,hh])
  have result := ts.trans tree
  refine ⟨y,run.seq (straight _ _ _ _),?_,?_,result,same,ptr.trans next,?_,?_,?_,?_,vy.trans v,vf.trans f,vr.trans r⟩
  · refine ⟨map.well,reg',map.lo,map.nodes,by rw [ptr,next];have := map.out;omega,
      map.split,result ▸ ((l.state x).set_valid p none map.tree),?_⟩
    intro q w live
    have mem : (l.state x).at q=some w := by
      rw [result,Tree.set_at] at live
      split at live
      · contradiction
      · exact live
    obtain ⟨lq,hq,eq,ts,hx,sv,path⟩ := map.desc q w mem
    refine ⟨lq,hq,(same _ lq (by omega)).symm.trans eq,ts,?_,?_,path⟩
    · rw [←same _ (by omega) (by omega)]
      exact sealed_transport same hx sv
    · rwa [←same _ (by omega) (by omega)]
  · exact ⟨z.trans (zero.trans ready.1),top.trans (solid _ (map.nodes _ l.root_mem).1).symm⟩
  · rw [solid _ (by have := map.lo;have := map.split;have := map.out;omega),label,rr]
  · intro i lo hi
    exact s i (by have := map.split;omega) hi
  · intro i hi
    have ne : i≠93 := by omega
    have e : y.index i=a.index i := by simp [y,PortDeadlineRead.root,after,act,setI,put,ne]
    exact e.trans (lowRegs i hi)
  · intro i high apart before
    exact (solid i high).trans (others i high apart before)


def TapeStream (x y : Ctrl F P) (xs : List (Entry (Lex P))) : Prop :=
  y.index 85=x.index 85+xs.length ∧
    ∀ i (h : i<xs.length), y.index (x.index 85+i)=x.index (xs[i].2+2)

theorem loopRun (m : Map l cutoff stop x) (h : Ready l x) {n : Nat}
    (card : PortDeadlineOrder.Tree.count (l.state x)=n) :
    ∃ y xs, Runs sc u loop x y ((28*d+17)*n+1) ∧
      Stream (l.state x) xs ∧ TapeStream x y xs ∧ Same cutoff stop x y ∧
      (∀ i, stop≤i → i<x.index 85 → y.index i=x.index i) ∧
      (∀ i<70, y.index i=x.index i) ∧
      (∀ i, 100≤i → i∉l.cells → i<x.index 85 → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  induction n generalizing x with
  | zero =>
    have empty (p : Route d) : (l.state x).at p=none := by
      cases e : (l.state x).at p with
      | none => rfl
      | some w =>
        have := PortDeadlineOrder.Tree.nonempty _ p e
        omega
    have rootZero : x.index l.root=0 := by
      by_cases z : x.index l.root=0
      · exact z
      have winner : (l.state x).best =
          some (PortDeadlineMerge.key x (x.index l.root),x.index l.root) := by
        simp [l.state_best,PortDeadlineMerge.cell,z]
      obtain ⟨p,w⟩ := (l.state x).best_present m.tree winner
      rw [empty] at w
      contradiction
    have stopNow : test x (.le 93 84) := by
      simp [test,h.1,h.2,rootZero]
    refine ⟨x,[],(Runs.stop sc u stopNow step).mono (by simp),.stop empty,
      ⟨by simp,?_⟩,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ => rfl,rfl,rfl,rfl⟩
    intro i hi
    simp at hi
  | succ n ih =>
    cases top : (l.state x).best with
    | none =>
      have empty (p : Route d) : (l.state x).at p=none := by
        cases e : (l.state x).at p with
        | none => rfl
        | some w =>
          obtain ⟨_,z,_⟩ := (l.state x).best_good m.tree p e
          rw [top] at z
          contradiction
      have := PortDeadlineOrder.Tree.count_empty _ empty
      omega
    | some e =>
      obtain ⟨p,mem⟩ := (l.state x).best_present m.tree top
      have nz : x.index l.root≠0 := by
        intro z
        rw [root_absent z] at top
        contradiction
      have cont : ¬test x (.le 93 84) := by
        simp [test,h.1,h.2,nz]
      obtain ⟨a,f,ma,ha,result,imm,ptr,emit,keep,lower,other,value,field,res⟩ :=
        stage (sc:=sc) (u:=u) m h top mem
      have next : PortDeadlineOrder.Tree.count (l.state a)=n := by
        rw [result]
        have := PortDeadlineOrder.Tree.count_remove _ p mem
        omega
      obtain ⟨y,xs,r,s,tag,sta,stb,lc,oc,vc,fc,rc⟩ := ih ma ha next
      have book : Stream (l.state x) (e::xs) := .take p top mem (result ▸ s)
      refine ⟨y,e::xs,(Runs.again cont f r).mono ?_,book,?_,?_,?_,?_,?_,vc.trans value,fc.trans field,rc.trans res⟩
      · rw [Nat.mul_succ];omega
      · refine ⟨by rw [tag.1,ptr,List.length_cons];omega,?_⟩
        intro i hi
        cases i with
        | zero =>
          have kept : y.index (x.index 85)=a.index (x.index 85) := stb _ m.out (by omega)
          simpa using kept.trans emit
        | succ j =>
          have js : j<xs.length := by simpa using hi
          have ix := tag.2 j js
          rw [ptr] at ix
          obtain ⟨r,live⟩ := (book.mem_iff xs[j]).mp
            (List.mem_cons_of_mem _ (List.getElem_mem js))
          obtain ⟨le,lt,_,_,_,_,_⟩ := m.desc r xs[j] live
          have equal := imm (xs[j].2+2) (by omega) lt
          rw [←equal] at ix
          simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ix
      · intro i lo hi
        exact (imm i lo hi).trans (sta i lo hi)
      · intro i lo hi
        exact (stb i lo (by omega)).trans (keep i lo hi)
      · intro i hi
        exact (lc i hi).trans (lower i hi)
      · intro i hi apart before
        exact (oc i hi apart (by omega)).trans (other i hi apart before)

theorem sortCompleteFrame (m : Map l cutoff stop x) :
    ∃ y xs, Runs sc u program x y ((28*d+17)*PortDeadlineOrder.Tree.count (l.state x)+3) ∧
      Stream (l.state x) xs ∧ xs.Pairwise (fun a b => a.1≤b.1) ∧
      xs.length=PortDeadlineOrder.Tree.count (l.state x) ∧ TapeStream x y xs ∧
      (∀ i<70, y.index i=x.index i) ∧
      (∀ i, 100≤i → i∉l.cells → i<x.index 85 → y.index i=x.index i) ∧ y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  let a := after sc x prep
  have inv (i : Nat) (p : i≠84) (q : i≠93) : a.index i=x.index i := by
    simp [a,prep,after,act,setI,put,p,q]
  have v : a.value=x.value := rfl
  have s (i : Nat) (hi : 100≤i) : a.index i=x.index i :=
    inv i (by omega) (by omega)
  have r (i : Nat) (hi : 100≤i) : x.index i=a.index i := (s i hi).symm
  have eq : l.state a=l.state x := l.state_same (fun i m' => by
    simp [PortDeadlineMerge.cell,PortDeadlineMerge.key,v,s i (m.nodes i m').1])
  have same : Same cutoff stop x a := fun i lo _ => r i (by have := m.lo;omega)
  have ptr : a.index 85=x.index 85 := inv _ (by decide) (by decide)
  have arm : Map l cutoff stop a := by
    refine ⟨m.well,(inv _ (by decide) (by decide)).trans m.root,m.lo,m.nodes,
      ptr.symm ▸ m.out,m.split,eq ▸ m.tree,?_⟩
    intro p w found
    rw [eq] at found
    obtain ⟨low,hi,point,j,h,b,path⟩ := m.desc p w found
    have keep := same (w.2+1) (by omega) (by omega)
    refine ⟨low,hi,(same _ low (by omega)).symm.trans point,j,?_,?_,path⟩
    · rw [←keep];exact sealed_transport same h b
    · rwa [←keep]
  have ready : Ready l a := by simp [Ready,a,prep,after,act,setI,put,m.root,s _ (m.nodes _ l.root_mem).1]
  obtain ⟨y,xs,run,stream,output,_,_,lc,oc,vc,fc,rc⟩ := loopRun (sc:=sc) (u:=u) arm ready rfl
  rw [eq] at run stream
  refine ⟨y,xs,((straight sc u x prep).seq run).mono (by simp [prep];omega),
    stream,stream.sorted m.tree,stream.count,?_,?_,?_,vc.trans v,fc,rc⟩
  rotate_left
  · intro i hi
    exact (lc i hi).trans (inv i (by omega) (by omega))
  · intro i hi apart before
    exact (oc i hi apart (by rwa [ptr])).trans (s i hi)
  refine ⟨output.1.trans (congrArg (·+xs.length) ptr),?_⟩
  intro i hi
  obtain ⟨q,mem⟩ := (stream.mem_iff xs[i]).mp (List.getElem_mem hi)
  obtain ⟨low,high,_,_,_,_,_⟩ := m.desc q xs[i] mem
  rw [←ptr]
  exact (output.2 i hi).trans (s _ (by have := m.lo;omega))

theorem sortWithOutside (m : Map l cutoff stop x) :
    ∃ y xs, Runs sc u program x y ((28*d+17)*PortDeadlineOrder.Tree.count (l.state x)+3) ∧
      Stream (l.state x) xs ∧ xs.Pairwise (fun a b => a.1≤b.1) ∧
      xs.length=PortDeadlineOrder.Tree.count (l.state x) ∧ TapeStream x y xs ∧
      (∀ i<70, y.index i=x.index i) ∧
      (∀ i, 100≤i → i∉l.cells → i<x.index 85 → y.index i=x.index i) ∧ y.value=x.value := by
  obtain ⟨y,xs,r,st,sorted,n,arr,lo,hi,v,_,_⟩ := sortCompleteFrame (sc:=sc) (u:=u) m
  exact ⟨y,xs,r,st,sorted,n,arr,lo,hi,v⟩

theorem sortWithLow (m : Map l cutoff stop x) :
    ∃ y xs, Runs sc u program x y ((28*d+17)*PortDeadlineOrder.Tree.count (l.state x)+3) ∧
      Stream (l.state x) xs ∧ xs.Pairwise (fun a b => a.1≤b.1) ∧
      xs.length=PortDeadlineOrder.Tree.count (l.state x) ∧ TapeStream x y xs ∧ (∀ i<70, y.index i=x.index i) := by
  obtain ⟨y,xs,r,st,ordered,n,arr,lo,_,_⟩ := sortWithOutside (sc:=sc) (u:=u) m
  exact ⟨y,xs,r,st,ordered,n,arr,lo⟩

theorem sort (m : Map l cutoff stop x) :
    ∃ y xs, Runs sc u program x y ((28*d+17)*PortDeadlineOrder.Tree.count (l.state x)+3) ∧
      Stream (l.state x) xs ∧ xs.Pairwise (fun a b => a.1≤b.1) ∧
      xs.length=PortDeadlineOrder.Tree.count (l.state x) ∧ TapeStream x y xs := by
  obtain ⟨y,xs,r,s,ok,c,o,_⟩ := sortWithLow (sc:=sc) (u:=u) m
  exact ⟨y,xs,r,s,ok,c,o⟩

#print axioms sortCompleteFrame
#print axioms sortWithOutside
#print axioms sort
#print axioms stage
end PortDeadlineSort
