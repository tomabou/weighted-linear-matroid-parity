import FiveScanIndex
/-! Continuation form of extracting the first non-forbidden point. It
uses one descent and rebuilds only the accumulated left-turn frames;
the records on the right are shared and not copied. -/
namespace PortIndexPath
open FiveScanIndex (Tree depth join same extract)
set_option linter.unusedSectionVars false

variable {V K : Type} [DecidableEq K]

structure Frame (V K : Type) where
  label : V
  right : Tree V K

def restore (block : V → K) : Tree V K → List (Frame V K) → Tree V K
  | t,[] => t
  | t, a::xs => restore block (join block t a.label a.right) xs

structure Result (V K : Type) where
  found : Option V
  tail : Tree V K
  stack : List (Frame V K)
  visits : Nat

def down (block : V → K) (key : K) : Tree V K → List (Frame V K) → Result V K
  | .nil, s => ⟨none,.nil,s,0⟩
  | .node _ left a right, s =>
    if same key left then
      if block a=key then
        let ans := down block key right s
        {ans with visits := ans.visits+1}
      else ⟨some a,right,s,1⟩
    else
      let ans := down block key left (⟨a,right⟩::s)
      {ans with visits := ans.visits+1}

theorem model (block : V → K) (key : K) (t : Tree V K) (s : List (Frame V K)) :
    let ans := down block key t s
    ans.found=(extract block key t).1 ∧
    restore block ans.tail ans.stack=restore block (extract block key t).2 s ∧
    ans.visits≤depth t ∧ ans.stack.length≤s.length+ans.visits := by
  induction t generalizing s with
  | nil => simp [down,extract,depth]
  | node m l x r li ri =>
    simp only [down,extract]
    split
    · split
      · obtain ⟨a,b,c,d⟩ := ri s
        refine ⟨a,b,?_,?_⟩
        · change (down block key r s).visits+1≤max (depth l) (depth r)+1
          have := Nat.le_max_right (depth l) (depth r)
          omega
        · change (down block key r s).stack.length≤s.length+((down block key r s).visits+1)
          omega
      · refine ⟨rfl,rfl,?_,?_⟩
        · change 1≤max (depth l) (depth r)+1
          omega
        · change s.length≤s.length+1
          omega
    · obtain ⟨a,b,c,d⟩ := li (⟨x,r⟩::s)
      refine ⟨a,b,?_,?_⟩
      · change (down block key l (⟨x,r⟩::s)).visits+1≤max (depth l) (depth r)+1
        have := Nat.le_max_left (depth l) (depth r)
        omega
      · simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using d

theorem steps (block : V → K) (key : K) (t : Tree V K) :
    let ans := down block key t []
    ans.visits+ans.stack.length≤2*depth t := by
  obtain ⟨_,_,v,b⟩ := model block key t []
  dsimp only at *
  simp only [List.length_nil,Nat.zero_add] at b
  omega

#print axioms model
#print axioms steps
end PortIndexPath
