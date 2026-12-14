import PortIndexCut
import PortIndexDue

/-! A real row-head packet: obtain the next endpoint pointer using the
persistent cursor, retain the actual tail, read the sender from an
unchanged caller word and compute its signed deadline. -/
namespace PortIndexPacket
open Lean.Grind PortChart ParityCode ParityMachine
open FiveScanIndex (Tree extract depth)
open PortIndexPhysical (Resident)
open PortIndexLoop (Entered)
open ParityPrice (Lex)
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

def prepare (sender : Nat) : List Atom := [.lit 50 sender,.get 50 50,.mov 51 83]
def score (sender : Nat) (direct : Bool) : Cmd :=
  block (prepare sender) ;;ₚ PortIndexDue.program direct

def price {F P : Type} [IntModule P] (x : Ctrl F P) (i : Nat) : Lex P :=
  ⟨x.value i,x.value (i+1)⟩

def deadline {F P : Type} [IntModule P] (x : Ctrl F P) (sender receiver : Nat) (direct : Bool) : Lex P :=
  let s := price x sender+price x receiver
  if direct then s else s+s

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

theorem scoreRun (sender : Nat) (direct : Bool)
    (loc : 100≤sender) (lp : 100≤x.index sender) (rp : 100≤x.index 83) :
    ∃ y, Runs sc u (score sender direct) x y 11 ∧
      PortIndexThreshold.limit y=deadline x (x.index sender) (x.index 83) direct ∧
      (∀ i, i∉[50,51,52,53] → y.index i=x.index i) ∧
      (∀ i, i≠8 → i≠9 → y.value i=x.value i) ∧ y.field=x.field ∧ y.result=x.result := by
  let a := after sc x (prepare sender)
  have no : sender≠50 := by omega
  have l : a.index 50=x.index sender := by simp [a,prepare,after,act,setI,put,no]
  have r : a.index 51=x.index 83 := by simp [a,prepare,after,act,setI,put,no]
  have vo : a.value=x.value := rfl
  obtain ⟨y,run,w,i,v,f,z⟩ :=
    PortIndexDue.run (sc:=sc) (u:=u) (x:=a) direct (by rwa [l]) (by rwa [r])
  refine ⟨y,(straight sc u x (prepare sender)).seq run,?_,?_,?_,f,z⟩
  · simp [w,PortIndexDue.due,PortIndexDue.pair,deadline,price,l,r,vo]
  · intro j mem
    simp only [List.mem_cons,List.not_mem_nil,or_false,_root_.not_or] at mem
    rw [i _ mem.2.2.1 mem.2.2.2]
    simp [a,prepare,after,act,setI,put,mem.1,mem.2.1,no]
  · intro j h k
    exact (v j h k).trans (congrFun vo j)

theorem stored_extract {n : Nat} {f ix : Nat → Nat} {t : Tree Nat Nat} {p i : Nat}
    (im : Resident n f ix t p) (mem : i∈FiveScanIndex.items t) : 100≤i ∧ i<n := by
  induction im with
  | nil => simp [FiveScanIndex.items] at mem
  | @node m l r v a lp rp h h' low lim _ _ _ _ _ left right il ir =>
    simp only [FiveScanIndex.items,List.mem_append,List.mem_cons] at mem
    rcases mem with hx|rfl|hy
    · exact il hx
    · exact ⟨low,lim⟩
    · exact ir hy

def program (sender : Nat) (direct : Bool) :=
  (PortIndexExtract.program ;;ₚ block [.lit 65 0]) ;;ₚ fork (.le 83 65) skip (score sender direct)

theorem runWithFrame {t : Tree Nat Nat} {cutoff k : Nat} {f : Nat → Nat}
    (sender : Nat) (direct : Bool) (en : Entered cutoff k f t [] x)
    (good : FiveScanIndex.Good f t) (alloc : x.index 60=cutoff) (top : x.index 93=x.index 87)
    (room : cutoff+4*depth t≤x.index 87) (ptr : 100≤sender) (inArena : sender<cutoff)
    (source : 100≤x.index sender) :
    ∃ y, Runs sc u (program sender direct) x y (80*depth t+16) ∧
      y.index 83=(extract f k t).1.getD 0 ∧
      (∃ more≤4*depth t, y.index 60=cutoff+more ∧
        Resident (cutoff+more) f y.index (extract f k t).2 (y.index 86)) ∧
      (∀ j, (extract f k t).1=some j → PortIndexThreshold.limit y=deadline x (x.index sender) j direct) ∧
      (∀ i, 100≤i → i<cutoff → y.index i=x.index i) ∧
      (∀ i, i≠8 → i≠9 → y.value i=x.value i) ∧ y.field=x.field ∧ y.result=x.result := by
  obtain ⟨a,run,received,space,back,frame,val,field,res⟩ :=
    PortIndexExtract.run (sc:=sc) (u:=u) en alloc top room
  obtain ⟨more,cap,ar,tail⟩ := space
  let b := after sc a [.lit 65 0]
  have keep (i : Nat) (ne : i≠65) : b.index i=a.index i := by simp [b,after,act,setI,put,ne]
  have zero : b.index 65=0 := by simp [b,after,act,setI,put]
  have command := run.seq (straight sc u a [.lit 65 0])
  have st : Resident (cutoff+more) f b.index (extract f k t).2 (b.index 86) := by
    rw [keep _ (by decide)]
    exact tail.transport (fun i lo _ => keep i (by omega))
  have tag := (keep 83 (by decide)).trans received
  cases win : (extract f k t).1 with
  | none =>
    have here : test b (.le 83 65) := by simp [test,tag,win,zero]
    refine ⟨b,(command.seq (Runs.yes here (Runs.skip sc u b) (score sender direct))).mono (by simp <;> omega),
      by simp [tag,win],⟨more,cap,(keep _ (by decide)).trans ar,by simpa [win] using st⟩,?_,
      (fun i lo hi => (keep _ (by omega)).trans (frame i lo hi)),
      (fun i _ _ => congrFun val i),field,res⟩
    intro j impossible
    contradiction
  | some j =>
    have orig : j∈FiveScanIndex.items t := by
      have eq := (FiveScanIndex.popped f k good).2.1
      rw [win] at eq
      have m : j∈FiveScanIndex.remaining f k t := by
        cases candidates : FiveScanIndex.remaining f k t with
        | nil => simp [candidates] at eq
        | cons v vs =>
          have e : j=v := by simpa [candidates] using eq
          simp [candidates,e]
      exact (List.mem_filter.mp m).1
    have ⟨lo,lim⟩ := stored_extract en.cur orig
    have exactPtr : b.index 83=j := by simpa [win] using tag
    have no : ¬test b (.le 83 65) := by simp [test,exactPtr,zero];omega
    have xsrc : b.index sender=x.index sender := (keep _ (by omega)).trans (frame _ ptr inArena)
    obtain ⟨y,travel,cost,mem,ym,yf,yr⟩ :=
      scoreRun (sc:=sc) (u:=u) (x:=b) sender direct ptr (by rwa [xsrc]) (by rwa [exactPtr])
    refine ⟨y,(command.seq (Runs.no no travel skip)).mono (by simp <;> omega),?_,?_,?_,
      (fun i ml mh => (mem i (by simp; omega)).trans ((keep i (by omega)).trans (frame i ml mh))),
      (fun i a b => (ym i a b).trans (congrFun val i)),yf.trans field,yr.trans res⟩
    · rw [mem _ (by decide),exactPtr];rfl
    · refine ⟨more,cap,?_,?_⟩
      · rw [mem _ (by decide),keep _ (by decide),ar]
      · rw [mem _ (by decide)]
        exact st.transport (fun i hi _ => mem _ (by simp <;> omega))
    · intro label h
      have e : label=j := Option.some.inj h.symm
      subst label
      have vb : b.value=x.value := val
      simpa [deadline,price,xsrc,exactPtr,vb] using cost

theorem run {t : Tree Nat Nat} {cutoff k : Nat} {f : Nat → Nat}
    (sender : Nat) (direct : Bool) (en : Entered cutoff k f t [] x)
    (good : FiveScanIndex.Good f t) (alloc : x.index 60=cutoff) (top : x.index 93=x.index 87)
    (room : cutoff+4*depth t≤x.index 87) (ptr : 100≤sender) (inArena : sender<cutoff)
    (source : 100≤x.index sender) :
    ∃ y, Runs sc u (program sender direct) x y (80*depth t+16) ∧
      y.index 83=(extract f k t).1.getD 0 ∧
      (∃ more≤4*depth t, y.index 60=cutoff+more ∧
        Resident (cutoff+more) f y.index (extract f k t).2 (y.index 86)) ∧
      (∀ j, (extract f k t).1=some j → PortIndexThreshold.limit y=deadline x (x.index sender) j direct) := by
  obtain ⟨y,h,i,r,s,_,_,_,_⟩ :=
    runWithFrame (sc:=sc) (u:=u) sender direct en good alloc top room ptr inArena source
  exact ⟨y,h,i,r,s⟩

#print axioms runWithFrame
#print axioms run
end PortIndexPacket
