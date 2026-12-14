import RollPower
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Fixed cursor loop for the Hadamard multiplication between the input
and output mode transforms. Base register d holds the saved depth, d+1
the left vector pointer. Neither vector need share storage with the
destination. -/
namespace RollProduct
open Lean.Grind RollCode RollLoops ParityMachine

def body (d : Nat) :=
  .atom (.prod 2 (d+1) 0) ;;ₛ .atom (.inc 2) ;;ₛ .atom (.inc (d+1)) ;;ₛ .atom (.inc 0)
def multiply (d : Nat) :=
  (.atom (.mov 5 2) ;;ₛ .loop 0 1 (body d)) ;;ₛ
    .atom (.mov 0 5) ;;ₛ .atom (.mov 1 2) ;;ₛ .atom (.mov 3 d)

variable {F : Type} [Field F] [DecidableEq F] {x y : Tape F}
  {d n t : Nat} {p q : Nat → F}

structure Source (x : Tape F) (d n : Nat) (p q : Nat → F) : Prop where
  index : 7 ≤ d
  endPtr : x.ix 1 = x.ix 0 + n
  leftSafe : x.ix (d+1) + n ≤ x.ix 2
  rightSafe : x.ix 1 ≤ x.ix 2
  left : ∀ i, i<n → x.mem (x.ix (d+1)+i) = p i
  right : ∀ i, i<n → x.mem (x.ix 0+i) = q i

structure Progress (x : Tape F) (d : Nat) (p q : Nat → F) (t : Nat) (y : Tape F) : Prop where
  start : y.ix 0 = x.ix 0+t
  stop : y.ix 1 = x.ix 1
  write : y.ix 2 = x.ix 2+t
  saved : y.ix 5 = x.ix 2
  depth : y.ix d = x.ix d
  base : y.ix (d+1) = x.ix (d+1)+t
  high : ∀ j, d+2 ≤ j → y.ix j = x.ix j
  keep : ∀ j, j < x.ix 2 → y.mem j = x.mem j
  value : ∀ i, i<t → y.mem (x.ix 2+i) = p i * q i

theorem start (s : Source x d n p q) :
    ∃ y, Runs (.atom (.mov 5 2)) x y 1 ∧ Progress x d p q 0 y := by
  have lo := s.index
  refine ⟨_,Runs.atom _ _,rfl,rfl,rfl,rfl,?_,?_,?_,fun _ _ => rfl,fun _ hi => by omega⟩
  all_goals simp only [act,setI,put,Nat.add_zero] <;> intros <;> split <;> first | rfl | omega

theorem step (s : Source x d n p q) (h : Progress x d p q t y) (lt : t<n) :
    ∃ z, Runs (body d) y z 4 ∧ Progress x d p q (t+1) z := by
  have lo := s.index
  have a := h.write
  have first := s.leftSafe
  have second := s.rightSafe
  have e := s.endPtr
  have left : y.mem (y.ix (d+1)) = p t := by
    rw [h.base,h.keep _ (by omega),s.left _ lt]
  have right : y.mem (y.ix 0) = q t := by
    rw [h.start,h.keep _ (by omega),s.right _ lt]
  let z := act (act (act (act y (.prod 2 (d+1) 0)) (.inc 2)) (.inc (d+1))) (.inc 0)
  have run : Runs (body d) y z 4 :=
    (Runs.atom _ _).seq ((Runs.atom _ _).seq ((Runs.atom _ _).seq (Runs.atom _ _)))
  have ix (j : Nat) (n0 : j≠0) (n1 : j≠d+1) (n2 : j≠2) : z.ix j = y.ix j := by
    simp only [z,act,setI,setF,put,n0,n1,n2,if_false]
  have mid : 2 ≠ d+1 := by omega
  have data (j : Nat) : z.mem j = if j=y.ix 2 then p t*q t else y.mem j := by
    simp only [z,act,setI,setF,put,left,right]
  refine ⟨z,run,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [z,act,setI,setF,put,h.start,Nat.add_assoc]
  · exact (ix _ (by omega) (by omega) (by omega)).trans h.stop
  · simp [z,act,setI,setF,put,mid,h.write,Nat.add_assoc]
  · exact (ix _ (by omega) (by omega) (by omega)).trans h.saved
  · exact (ix _ (by omega) (by omega) (by omega)).trans h.depth
  · have ne : d+1 ≠ 2 := by omega
    simp [z,act,setI,setF,put,ne,h.base,Nat.add_assoc]
  · intro j hj
    exact (ix j (by omega) (by omega) (by omega)).trans (h.high _ hj)
  · intro j hj
    rw [data,if_neg (by omega : j ≠ y.ix 2),h.keep _ hj]
  · intro i hi
    rw [data]
    by_cases eq : i=t
    · subst i;rw [h.write,if_pos rfl]
    · rw [if_neg (by omega : x.ix 2+i ≠ y.ix 2),h.value i (by omega)]

structure Result (x : Tape F) (d n : Nat) (p q : Nat → F) (y : Tape F) : Prop where
  start : y.ix 0 = x.ix 2
  stop : y.ix 1 = x.ix 2 + n
  write : y.ix 2 = y.ix 1
  depth : y.ix 3 = x.ix d
  high : ∀ j, d+2 ≤ j → y.ix j = x.ix j
  keep : ∀ j, j < x.ix 2 → y.mem j = x.mem j
  value : ∀ i, i<n → y.mem (y.ix 0+i) = p i * q i

theorem product (s : Source x d n p q) :
    ∃ y, Runs (multiply d) x y (n*6+5) ∧ Result x d n p q y := by
  have lo := s.index
  obtain ⟨w,e,r⟩ := start s
  obtain ⟨z,g,h⟩ := iterate (i:=0) (j:=1) (body:=body d) (n:=n) (k:=4)
    (Progress x d p q) r
    (fun _ hi _ inv => ⟨by rw [inv.start,inv.stop,s.endPtr];omega,step s inv hi⟩)
    (fun _ inv => by rw [inv.start,inv.stop,s.endPtr];exact Nat.le_refl _)
  let y := act (act (act z (.mov 0 5)) (.mov 1 2)) (.mov 3 d)
  have bodyRun : Runs (multiply d) x y (n*6+5) :=
    ((e.seq g).seq ((Runs.atom _ _).seq ((Runs.atom _ _).seq (Runs.atom _ _)))).mono (by omega)
  have fst : y.ix 0 = x.ix 2 := h.saved
  refine ⟨y,bodyRun,fst,h.write,rfl,?_,?_,h.keep,?_⟩
  · simp only [y,act,setI,put,if_true,show d ≠ 1 by omega,show d ≠ 0 by omega,if_false,h.depth]
  · intro j hj
    simp only [y,act,setI,put,show j ≠ 3 by omega,show j ≠ 1 by omega,
      show j ≠ 0 by omega,if_false,h.high _ hj]
  · intro i hi
    rw [fst]
    exact h.value i hi

#print axioms step
#print axioms product
end RollProduct
