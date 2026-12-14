import PortDeadlineModel
/-! The ancestor table record builder in two real blocks. Address
arithmetic uses literal-length sequences of index increments only. -/
namespace PortDeadlinePack
open Lean.Grind PortChart ParityCode ParityMachine
open PortDeadlineWalk (words Job)
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def address : List Atom :=
  [.mov 67 60,.inc 67,.mov 68 67,.inc 68,.mov 69 68,.inc 69]
def publish : List Atom := [.save 60 61,.save 67 62,.save 68 63,.save 69 64]
def next : List Atom := [.inc 69,.mov 60 69,.inc 61,.inc 62,.inc 62,.inc 63,.inc 63]
def program : Cmd := block address ;;ₚ block publish ;;ₚ block next

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

structure Addressed (x y : Ctrl F P) : Prop where
  a : y.index 67=x.index 60+1
  b : y.index 68=x.index 60+2
  c : y.index 69=x.index 60+3
  same : ∀ i, i<67 ∨ 69<i → y.index i=x.index i
  val : y.value=x.value
  field : y.field=x.field
  result : y.result=x.result

theorem addressed : Addressed x (after sc x address) := by
  refine ⟨?_,?_,?_,?_,rfl,rfl,rfl⟩
  · simp [address,after,act,setI,put]
  · simp [address,after,act,setI,put] <;> omega
  · simp [address,after,act,setI,put] <;> omega
  · intro i h
    have a : i≠67 := by omega
    have b : i≠68 := by omega
    have c : i≠69 := by omega
    simp [address,after,act,setI,put,a,b,c]

structure Four (x : Ctrl F P) (b : Nat) : Prop where
  a : x.index 60=b
  p : x.index 67=b+1
  q : x.index 68=b+2
  r : x.index 69=b+3

def data (x : Ctrl F P) (i b : Nat) : Nat :=
  if i=b then x.index 61 else
  if i=b+1 then x.index 62 else
  if i=b+2 then x.index 63 else
  if i=b+3 then x.index 64 else x.index i

theorem published {b : Nat} (h : Four x b) (lo : 100≤b) :
    ∀ i, (after sc x publish).index i=data x i b := by
  have ne (i k : Nat) (hi : i<100) : i≠b+k := by omega
  have nb (i : Nat) (hi : i<100) : i≠b := by omega
  intro i
  simp [publish,after,act,setI,put,data,h.a,h.p,h.q,h.r,
    ne 67 1 (by decide),ne 68 1 (by decide),ne 68 2 (by decide),ne 69 1 (by decide),
    ne 69 2 (by decide),ne 69 3 (by decide),
    ne 62 1 (by decide),ne 62 2 (by decide),ne 63 1 (by decide),ne 63 2 (by decide),
    ne 64 1 (by decide),ne 64 2 (by decide),ne 64 3 (by decide),
    nb 67 (by decide),nb 68 (by decide),nb 69 (by decide),nb 62 (by decide),
    nb 63 (by decide),nb 64 (by decide)]
  by_cases x0 : i=b <;> by_cases x1 : i=b+1 <;> by_cases x2 : i=b+2 <;>
    by_cases x3 : i=b+3 <;> simp_all <;> omega

structure Advance (x y : Ctrl F P) : Prop where
  ptr : y.index 60=x.index 69+1
  dst : y.index 61=x.index 61+1
  left : y.index 62=x.index 62+2
  right : y.index 63=x.index 63+2
  par : y.index 64=x.index 64
  end' : y.index 66=x.index 66
  same : ∀ i, i<60 ∨ 69<i → y.index i=x.index i
  val : y.value=x.value
  field : y.field=x.field
  result : y.result=x.result

theorem advanced : Advance x (after sc x next) := by
  have p (a : Nat) : a+1+1=a+2 := by omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,rfl,rfl,rfl⟩
  all_goals try intro i il
  all_goals simp [next,after,act,setI,put,p]
  all_goals
    have h (k : Nat) (s : 60≤k ∧ k≤69) : i≠k := by omega
    simp [h 60 (by decide),h 61 (by decide),h 62 (by decide),h 63 (by decide),h 69 (by decide)]

theorem packed (hi : 100≤x.index 60) :
    ∃ y, Runs sc u program x y 17 ∧
      words y (x.index 60)=⟨x.index 61,x.index 62,x.index 63,x.index 64⟩ ∧
      y.index 60=x.index 60+4 ∧ y.index 61=x.index 61+1 ∧
      y.index 62=x.index 62+2 ∧ y.index 63=x.index 63+2 ∧
      y.index 64=x.index 64 ∧ y.index 66=x.index 66 ∧
      (∀ i, 100≤i → (i<x.index 60 ∨ x.index 60+4≤i) → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result ∧
      (∀ i, i<60 ∨ (69<i ∧ i<100) → y.index i=x.index i) := by
  let a := after sc x address
  let b := after sc a publish
  let y := after sc b next
  have t : Addressed x a := addressed
  have a60 : a.index 60=x.index 60 := t.same 60 (.inl (by decide))
  have p := published (sc:=sc) (x:=a) ⟨a60,t.a,t.b,t.c⟩ hi
  have fix (i : Nat) (lo : i<100) : b.index i=a.index i := by
    have ne (j : Nat) : i≠x.index 60+j := by omega
    have ne' : i≠x.index 60 := by omega
    rw [p i]
    simp [data,ne,ne']
  have v : Advance b y := advanced
  have hval : b.value=a.value := rfl
  have hf : b.field=a.field := rfl
  have hr : b.result=a.result := rfl
  have tape (i : Nat) (lo : 100≤i) : y.index i=data a i (x.index 60) :=
    (v.same i (.inr (by omega))).trans (p i)
  refine ⟨y,(straight _ _ _ _).seq ((straight _ _ _ _).seq (straight _ _ _ _)),
    ?_,?_,?_,?_,?_,?_,?_,?_,v.val.trans (hval.trans t.val),
    v.field.trans (hf.trans t.field),v.result.trans (hr.trans t.result),?_⟩
  · simp only [words,tape _ hi,tape _ (show 100≤x.index 60+1 by omega),
      tape _ (show 100≤x.index 60+2 by omega),tape _ (show 100≤x.index 60+3 by omega)]
    have d10 : x.index 60+1≠x.index 60 := by omega
    have d20 : x.index 60+2≠x.index 60 := by omega
    have d30 : x.index 60+3≠x.index 60 := by omega
    have d21 : x.index 60+2≠x.index 60+1 := by omega
    have d31 : x.index 60+3≠x.index 60+1 := by omega
    have d32 : x.index 60+3≠x.index 60+2 := by omega
    simp [data,d10,d20,d30,d21,d31,d32,
      t.same 61 (.inl (by decide)),t.same 62 (.inl (by decide)),
      t.same 63 (.inl (by decide)),t.same 64 (.inl (by decide))]
  · rw [v.ptr,fix 69 (by decide),t.c]
  · rw [v.dst,fix 61 (by decide),t.same 61 (.inl (by decide))]
  · rw [v.left,fix 62 (by decide),t.same 62 (.inl (by decide))]
  · rw [v.right,fix 63 (by decide),t.same 63 (.inl (by decide))]
  · rw [v.par,fix 64 (by decide),t.same 64 (.inl (by decide))]
  · rw [v.end',fix 66 (by decide),t.same 66 (.inl (by decide))]
  · intro i lo out
    have ne (j : Nat) (hj : j<4) : i≠x.index 60+j := by omega
    have ne' : i≠x.index 60 := by omega
    rw [tape i lo]
    simp [data,ne',ne 1 (by decide),ne 2 (by decide),ne 3 (by decide),
      t.same _ (.inr (by omega : 69<i))]
  · intro i low
    have ne : i<60 ∨ 69<i := by omega
    have m : i<67 ∨ 69<i := by omega
    exact (v.same i ne).trans ((fix i (by omega)).trans (t.same i m))

#print axioms packed
end PortDeadlinePack
