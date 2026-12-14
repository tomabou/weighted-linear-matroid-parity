import PortLaneRead
import PortDeadlineSort

/-! Publish the actual new head of one lane and update the physical heap.
The chosen record contains the leaf and ancestor addresses: the program
reads these, without a caller supplying the update path as data. -/
namespace PortLanePublish
open Lean.Grind PortChart ParityCode ParityMachine
open PortDeadlineModel (HeapLayout cand)
open PortDeadlineTree (Route)
open PortDeadlineWalk (Chain)
set_option maxHeartbeats 1700000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def prepare : List Atom :=
  [.mov 94 70,.inc 94,.get 72 70,.mov 71 70,.get 70 94,.lit 65 0]
def hide : Cmd := fork (.le 83 65) (block [.lit 71 0]) skip
def program : Cmd := PortLaneStamp.program ;;ₚ block prepare ;;ₚ hide ;;ₚ PortDeadlineUpdate.program

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

structure Prepared (x y : Ctrl F P) : Prop where
  parent : y.index 70=x.index (x.index 70+1)
  leaf : y.index 72=x.index (x.index 70)
  pointer : y.index 71=x.index 70
  zero : y.index 65=0
  receiver : y.index 83=x.index 83
  keep : ∀ i≥100, y.index i=x.index i
  keepSmall : ∀ i<65, y.index i=x.index i
  val : y.value=x.value
  field : y.field=x.field
  result : y.result=x.result

theorem prepared (lo : 100≤x.index 70) : Prepared x (after sc x prepare) := by
  have no (i : Nat) (h : i<100) : x.index 70≠i := by omega
  set_option maxRecDepth 1000 in
  refine ⟨?_,?_,?_,?_,?_,?_,?_,rfl,rfl,rfl⟩
  · simp [prepare,after,act,setI,put,no 70 (by decide),no 71 (by decide),no 93 (by decide),no 94 (by decide)]
  · simp [prepare,after,act,setI,put,no 94 (by decide)]
  · simp [prepare,after,act,setI,put]
  · simp [prepare,after,act,setI,put]
  · simp [prepare,after,act,setI,put]
  · intro i hi
    have n (j : Nat) (h : j<100) : i≠j := by omega
    simp [prepare,after,act,setI,put,n 65 (by decide),n 70 (by decide),n 71 (by decide),n 72 (by decide),n 94 (by decide)]
  · intro i hi
    have n (j : Nat) (h : 65≤j) : i≠j := by omega
    simp [prepare,after,act,setI,put,n 65 (by decide),n 70 (by decide),n 71 (by decide),n 72 (by decide),n 94 (by decide)]

theorem hideRun (zero : x.index 65=0) :
    ∃ y, Runs sc u hide x y 2 ∧ y.index 71=(if x.index 83=0 then 0 else x.index 71) ∧
      (∀ i, i≠71 → y.index i=x.index i) ∧ y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  by_cases e : x.index 83=0
  · have h : test x (.le 83 65) := by simp [test,e,zero]
    refine ⟨setI x 71 0,Runs.yes h (straight sc u x [.lit 71 0]) skip,?_,?_,rfl,rfl,rfl⟩
    · simp [setI,put,e]
    · intro i no; simp [setI,put,no]
  · have h : ¬test x (.le 83 65) := by simp [test,e,zero]
    refine ⟨x,Runs.no h (Runs.skip _ _ _) _,by simp [e],fun _ _ => rfl,rfl,rfl,rfl⟩

#print axioms prepared
#print axioms hideRun
end PortLanePublish
