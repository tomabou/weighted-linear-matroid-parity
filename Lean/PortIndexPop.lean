import PortIndexLoop

/-! Read one continuation from the actual stack and move the recovered
left tail into the cached-node allocator input registers. -/
namespace PortIndexPop
open Lean.Grind PortChart ParityCode ParityMachine
set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def readFrame : List Atom :=
  [.dec 93,.get 63 93,.dec 93,.get 62 93,.get 64 62,.mov 61 86]

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

structure Got (x y : Ctrl F P) (p : Nat) : Prop where
  top : y.index 93=p
  left : y.index 61=x.index 86
  right : y.index 63=x.index (p+1)
  label : y.index 62=x.index p
  tag : y.index 64=x.index (x.index p)
  frame : ∀ i, i∉[61,62,63,64,93] → y.index i=x.index i
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result

theorem read (start : x.index 93=p+2) (lo : 100≤p) (label : 100≤x.index p) :
    Got x (after sc x readFrame) p := by
  have ne (i : Nat) (h : i<100) : p≠i := by omega
  have ne' (i : Nat) (h : i<100) : p+1≠i := by omega
  have nl (i : Nat) (h : i<100) : x.index p≠i := by omega
  have add : p+2-1=p+1 := by omega
  have add' : p+1-1=p := by omega
  refine ⟨?_,?_,?_,?_,?_,?_,rfl,rfl,rfl⟩
  all_goals try intro i excluded
  all_goals simp [readFrame,after,act,setI,put,start,add,add',ne 93 (by decide),ne 63 (by decide),
    ne' 93 (by decide),nl 93 (by decide),nl 62 (by decide),nl 63 (by decide)]
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false,_root_.not_or] at excluded
  all_goals grind only

theorem run (start : x.index 93=p+2) (lo : 100≤p) (label : 100≤x.index p) :
    ∃ y, Runs sc u (block readFrame) x y 6 ∧ Got x y p :=
  ⟨_,straight _ _ _ _,read start lo label⟩

#print axioms run
end PortIndexPop
