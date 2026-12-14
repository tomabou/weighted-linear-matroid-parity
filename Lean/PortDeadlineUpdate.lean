import PortDeadlineWalk

/-! Physically replace (or clear with zero) one leaf pointer and run the
constant-size upward loop. The index records cannot overlap the changing
tree. Neither the arithmetic tape nor the answer tape can be altered. -/
namespace PortDeadlineUpdate
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
open Lean.Grind PortChart ParityCode ParityMachine PortDeadlineWalk

def write : List Atom := [.mov 74 70,.lit 75 0,.save 72 71]
def program : Cmd := block write ;;ₚ loop

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

structure LeafPlaced (x y : Ctrl F P) : Prop where
  cursor : y.index 74=x.index 70
  zero : y.index 75=0
  tape : ∀ i, i<73 ∨ 75<i → y.index i=if i=x.index 72 then x.index 71 else x.index i
  weight : y.value=x.value
  field : y.field=x.field
  result : y.result=x.result

theorem placed (hi : 100≤x.index 72) : LeafPlaced x (after sc x write) := by
  have no74 : (74:Nat)≠x.index 72 := by omega
  have no75 : (75:Nat)≠x.index 72 := by omega
  refine ⟨?_,?_,?_,rfl,rfl,rfl⟩
  all_goals try intro i lo
  all_goals simp [write,after,act,setI,put,no74,no75]
  all_goals have n74 : i≠74 := by omega
  all_goals have n75 : i≠75 := by omega
  all_goals simp [n74,n75]

theorem Trace.frame {r : Nat} {a b : Ctrl F P} {js : List Job} (h : Trace r a js b) :
    b.value=a.value ∧ b.field=a.field ∧ b.result=a.result := by
  induction h with
  | stop => exact ⟨rfl,rfl,rfl⟩
  | go move _ ih => exact ⟨ih.1.trans move.vals,ih.2.1.trans move.field,ih.2.2.trans move.result⟩

def replay (x : Ctrl F P) : List Job → Ctrl F P
  | [] => x
  | j::js => replay {x with index := update x j} js

theorem replay_agrees {a b : Ctrl F P} {js : List Job}
    (hi : ∀ i>82, a.index i=b.index i) (value : a.value=b.value)
    (large : ∀ j ∈ js, 100≤j.left ∧ 100≤j.right ∧ 100≤j.dst) :
    ∀ i>82, (replay a js).index i=(replay b js).index i := by
  induction js generalizing a b with
  | nil => exact hi
  | cons j js ih =>
    obtain ⟨l,r,_⟩ := large j List.mem_cons_self
    have ea : PortDeadlineMerge.cell a j.left=PortDeadlineMerge.cell b j.left := by
      simp [PortDeadlineMerge.cell,PortDeadlineMerge.key,value,hi j.left (by omega)]
    have eb : PortDeadlineMerge.cell a j.right=PortDeadlineMerge.cell b j.right := by
      simp [PortDeadlineMerge.cell,PortDeadlineMerge.key,value,hi j.right (by omega)]
    refine ih (a:={a with index := update a j}) (b:={b with index := update b j}) ?_ value
      (fun t tm => large t (List.mem_cons_of_mem _ tm))
    intro i lo
    simp [update,ea,eb,hi i lo]

theorem Chain.large {r p : Nat} {js : List Job} (h : Chain x r p js) :
    ∀ j ∈ js, 100≤j.left ∧ 100≤j.right ∧ 100≤j.dst := by
  induction js generalizing p with
  | nil => simp
  | cons j js ih =>
    obtain ⟨_,_,dst,_,l,r,rest⟩ := h
    intro i hi
    rcases List.mem_cons.mp hi with eq | tail
    · exact eq ▸ ⟨l,r,dst⟩
    · exact ih rest i tail

theorem Trace.replays {r : Nat} {a b : Ctrl F P} {js : List Job} (h : Trace r a js b)
    (large : ∀ j ∈ js, 100≤j.left ∧ 100≤j.right ∧ 100≤j.dst) :
    ∀ i>82, b.index i=(replay a js).index i := by
  induction h with
  | stop => intros; rfl
  | @go a m y j js sn _ ih =>
    have sub t ht := large t (List.mem_cons_of_mem j ht)
    intro i lo
    exact (ih sub i lo).trans
      (replay_agrees (a:=m) (b:={a with index := update a j}) (fun i hi => sn.out i (.inr hi)) sn.vals sub i lo)

theorem Trace.keepsLow {r : Nat} {x y : Ctrl F P} {js : List Job} (h : Trace r x js y)
    (hi : ∀ j∈js, 100≤j.dst) : ∀ i<73, y.index i=x.index i := by
  induction h with
  | stop => intros; rfl
  | @go _ _ _ j js sn _ ih =>
    intro i low
    have no : i≠j.dst := by have := hi j List.mem_cons_self;omega
    have k := sn.out i (.inl low)
    rw [update,ite_eq_right no] at k
    exact (ih (fun t h => hi t (List.mem_cons_of_mem _ h)) i low).trans k

theorem runsWithFrame {r : Nat} {js : List Job} (sep : 100≤r)
    (lo : 100≤x.index 72) (before : x.index 72<r) (h : Chain x r (x.index 70) js) :
    ∃ y, Runs sc u program x y (28*js.length+4) ∧ y.index 74=0 ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result ∧
      (∀ i>82, y.index i=(replay (setI x (x.index 72) (x.index 71)) js).index i) ∧
      (∀ i<73, y.index i=x.index i) := by
  let a := after sc x write
  have p : LeafPlaced x a := placed lo
  have imm (i : Nat) (hi : r≤i) : x.index i=a.index i := by
    have ne : i≠x.index 72 := by omega
    rw [p.tape i (.inr (by omega)),ite_eq_right ne]
  have c := h.agrees imm
  rw [←p.cursor] at c
  obtain ⟨y,run,done,trace⟩ := PortDeadlineWalk.runs (sc:=sc) (u:=u) sep p.zero c
  obtain ⟨v,f,ans⟩ := Trace.frame trace
  refine ⟨y,((straight sc u x write).seq run).mono (by simp [write];omega),
    done,v.trans p.weight,f.trans p.field,ans.trans p.result,?_,?_⟩
  · intro i hl
    have eqs (j : Nat) (hj : 82<j) :
        a.index j=(setI x (x.index 72) (x.index 71)).index j := p.tape j (.inr (by omega))
    exact (Trace.replays trace (Chain.large c) i hl).trans (replay_agrees eqs p.weight (Chain.large c) i hl)
  · intro i hi
    have before := p.tape i (.inl hi)
    have ne : i≠x.index 72 := by omega
    rw [ite_eq_right ne] at before
    exact (Trace.keepsLow trace (fun j m => (Chain.large c j m).2.2) i hi).trans before

theorem runs {r : Nat} {js : List Job} (sep : 100≤r)
    (lo : 100≤x.index 72) (before : x.index 72<r) (h : Chain x r (x.index 70) js) :
    ∃ y, Runs sc u program x y (28*js.length+4) ∧ y.index 74=0 ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result ∧
      ∀ i>82, y.index i=(replay (setI x (x.index 72) (x.index 71)) js).index i := by
  obtain ⟨y,r,p,v,f,a,s,_⟩ := runsWithFrame (sc:=sc) (u:=u) sep lo before h
  exact ⟨y,r,p,v,f,a,s⟩

#print axioms runsWithFrame

#print axioms runs
end PortDeadlineUpdate
