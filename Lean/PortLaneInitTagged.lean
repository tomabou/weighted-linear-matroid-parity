import PortLaneTag
import PortLaneSelect

/-! Initialize one persistent record without touching the heap or a cursor
node. A lane's receiver and deadline are published only after extraction. -/
namespace PortLaneInitTagged
open Lean.Grind PortChart ParityCode ParityMachine
set_option maxHeartbeats 1750000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def write (direct row : Bool) : List Atom :=
  [.mov 94 70,.lit 65 0,.lit 95 (PortLaneTag.word direct row),
   .save 94 72,.inc 94,.save 94 71,.inc 94,.save 94 50,.inc 94,.save 94 65,
   .inc 94,.save 94 86,.inc 94,.save 94 95]

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

structure Installed (x y : Ctrl F P) (direct row : Bool) : Prop where
  addr : y.index (x.index 70)=x.index 72
  chain : y.index (x.index 70+1)=x.index 71
  sender : y.index (x.index 70+2)=x.index 50
  receiver : y.index (x.index 70+3)=0
  tail : y.index (x.index 70+4)=x.index 86
  mode : y.index (x.index 70+5)=(PortLaneTag.word direct row)
  keep : ∀ i, (i<x.index 70 ∨ x.index 70+6≤i) →
    i≠65 → i≠94 → i≠95 → y.index i=x.index i
  value : y.value=x.value
  field : y.field=x.field
  result : y.result=x.result

theorem installed (direct row : Bool) (hi : 100≤x.index 70) :
    Installed x (after sc x (write direct row)) direct row := by
  have ne (i : Nat) (q : Nat) (h : q<100) : x.index 70+i≠q := by omega
  have ne' (q : Nat) (i : Nat) (h : q<100) : q≠x.index 70+i := by omega
  have baseNE (j : Nat) (h : j<100) : j≠x.index 70 := by omega
  have NEbase (j : Nat) (h : j<100) : x.index 70≠j := by omega
  have s2 : x.index 70+1+1=x.index 70+2 := by omega
  have s3 : x.index 70+2+1=x.index 70+3 := by omega
  have s4 : x.index 70+3+1=x.index 70+4 := by omega
  have s5 : x.index 70+4+1=x.index 70+5 := by omega
  have unequal (i j : Nat) (h : i≠j) : x.index 70+i≠x.index 70+j := by omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,rfl,rfl,rfl⟩
  all_goals try intro i out sa sb sc
  all_goals simp [write,after,act,setI,put,s2,s3,s4,s5,
    baseNE 94 (by decide),baseNE 95 (by decide),baseNE 65 (by decide),
    baseNE 72 (by decide),baseNE 71 (by decide),baseNE 50 (by decide),baseNE 86 (by decide),
    NEbase 94 (by decide),NEbase 95 (by decide),
    ne _ 94 (by decide),ne _ 95 (by decide),ne' 94 _ (by decide),ne' 95 _ (by decide),
    ne' 65 _ (by decide), ne' 72 _ (by decide),ne' 71 _ (by decide),ne' 50 _ (by decide),
    ne' 86 _ (by decide),
    unequal 0 1 (by decide),unequal 0 2 (by decide),unequal 0 3 (by decide),
    unequal 0 4 (by decide),unequal 0 5 (by decide),
    unequal 1 2 (by decide),unequal 1 3 (by decide),unequal 1 4 (by decide),unequal 1 5 (by decide),
    unequal 2 3 (by decide),unequal 2 4 (by decide),unequal 2 5 (by decide),
    unequal 3 4 (by decide),unequal 3 5 (by decide),unequal 4 5 (by decide)]
  all_goals
    have neq (j : Nat) (h : j<6) : i≠x.index 70+j := by omega
    have no : i≠x.index 70 := by omega
    simp [sa,sb,sc,no,neq 0 (by decide),neq 1 (by decide),neq 2 (by decide),neq 3 (by decide),
      neq 4 (by decide),neq 5 (by decide)]

theorem run (direct row : Bool) (hi : 100≤x.index 70) :
    ∃ y, Runs sc u (block (write direct row)) x y 14 ∧ Installed x y direct row :=
  ⟨_,straight _ _ _ _,installed direct row hi⟩

#print axioms run
end PortLaneInitTagged
