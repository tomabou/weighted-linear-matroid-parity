import PortLaneStamp

/-! Read the actual endpoint labels and successor cursor of the winner
from a lane record. The chosen lane is the cached heap record pointer;
there is no independent label witness fed into the RAM program. -/
namespace PortLaneRead
open Lean.Grind PortChart ParityCode ParityMachine
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def load : List Atom :=
  [.mov 94 83,.inc 94,.inc 94,.get 50 94,.inc 94,.get 51 94,
   .inc 94,.get 86 94,.mov 52 50,.inc 52,.mov 53 51,.inc 53,
   .get 22 52,.get 23 53]

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

structure Read (x y : Ctrl F P) : Prop where
  sender : y.index 50=x.index (x.index 83+2)
  receiver : y.index 51=x.index (x.index 83+3)
  tail : y.index 86=x.index (x.index 83+4)
  senderLabel : y.index 22=x.index (x.index (x.index 83+2)+1)
  receiverLabel : y.index 23=x.index (x.index (x.index 83+3)+1)
  frame : ∀ i, i∉[22,23,50,51,52,53,86,94] → y.index i=x.index i
  values : y.value=x.value
  field : y.field=x.field
  result : y.result=x.result

theorem read (hp : 100≤x.index 83)
    (lp : 100≤x.index (x.index 83+2)) (rp : 100≤x.index (x.index 83+3)) :
    Read x (after sc x load) := by
  have no (i d : Nat) (lo : i<100) : x.index 83+d≠i := by omega
  have antiL (i : Nat) (lo : i<100) : x.index (x.index 83+2)+1≠i := by omega
  have antiR (i : Nat) (lo : i<100) : x.index (x.index 83+3)+1≠i := by omega
  have a₂ : x.index 83+1+1=x.index 83+2 := by omega
  have a₃ : x.index 83+2+1=x.index 83+3 := by omega
  have a₄ : x.index 83+3+1=x.index 83+4 := by omega
  refine ⟨?_,?_,?_,?_,?_,?_,rfl,rfl,rfl⟩
  all_goals try intro i hi
  all_goals simp [load,after,act,setI,put,a₂,a₃,a₄,
    no 94 2 (by decide),no 94 3 (by decide),no 94 4 (by decide),
    no 50 3 (by decide),no 50 4 (by decide),no 51 4 (by decide),
    antiL 94 (by decide),antiL 50 (by decide),antiL 51 (by decide),antiL 86 (by decide),
    antiL 52 (by decide),antiL 53 (by decide),antiR 94 (by decide),antiR 50 (by decide),
    antiR 51 (by decide),antiR 86 (by decide),antiR 52 (by decide),antiR 53 (by decide),
    antiR 22 (by decide)]
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false,_root_.not_or] at hi
  all_goals simp [*]

theorem run (hp : 100≤x.index 83)
    (lp : 100≤x.index (x.index 83+2)) (rp : 100≤x.index (x.index 83+3)) :
    ∃ y, Runs sc u (block load) x y 14 ∧ Read x y :=
  ⟨_,straight _ _ _ _,read hp lp rp⟩

#print axioms run
end PortLaneRead
