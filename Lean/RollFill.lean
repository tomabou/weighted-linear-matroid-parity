import RollLoops
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Fixed code for one interval of a padded row. Register 0 is the
source pointer, 2 the allocator, 5 the column number. Only field cells
0 and 1 are scratch. An empty interval still pays for its final test. -/
namespace RollFill
open Lean.Grind ParityMachine RollCode RollLoops
variable {F : Type} [Field F] [DecidableEq F] {x y : Tape F}
  {k n stop : Nat} {copy : Bool}

def advance := .atom (.inc 2) ;;ₛ .atom (.inc 5)
def tick (copy : Bool) := if copy then
    ((.atom (.load 1 0) ;;ₛ .atom (.store 2 1)) ;;ₛ .atom (.inc 0)) ;;ₛ advance
  else .atom (.store 2 0) ;;ₛ advance

def interval (copy : Bool) (stop : Nat) := Cmd.loop 5 stop (tick copy)
def free (j : Nat) := j ≠ 0 ∧ j ≠ 2 ∧ j ≠ 5

structure Piece (x : Tape F) (copy : Bool) (k : Nat) (y : Tape F) : Prop where
  src : y.ix 0 = x.ix 0 + (if copy then k else 0)
  dest : y.ix 2 = x.ix 2 + k
  col : y.ix 5 = x.ix 5 + k
  fixed : ∀ j, free j → y.ix j = x.ix j
  zero : y.mem 0 = 0
  stable : ∀ j, 2≤j → j<x.ix 2 → y.mem j = x.mem j
  data : ∀ i, i<k → y.mem (x.ix 2+i) = if copy then x.mem (x.ix 0+i) else 0

omit [DecidableEq F] in
theorem initial (copy : Bool) (zero : x.mem 0 = 0) : Piece x copy 0 x :=
  ⟨by simp,rfl,rfl,fun _ _ => rfl,zero,fun _ _ _ => rfl,fun _ h => by omega⟩

theorem single (copy : Bool) (x : Tape F) (pos : 2≤x.ix 2) (zero : x.mem 0 = 0) :
    ∃ y, Runs (tick copy) x y 5 ∧ Piece x copy 1 y := by
  cases copy
  · refine ⟨_,((Runs.atom _ (.store 2 0)).seq
      ((Runs.atom _ (.inc 2)).seq (Runs.atom _ (.inc 5)))).mono (by decide),
      rfl,rfl,rfl,?_,?_,?_,?_⟩
    · intro j hj
      simp [act,setF,setI,put,hj.2.1,hj.2.2]
    · simp [act,setF,setI,put,show 0≠x.ix 2 by omega,zero]
    · intro j _ hi
      simp [act,setF,setI,put,show j≠x.ix 2 by omega]
    intro i hi
    simp [act,setF,setI,put,show i=0 by omega,zero,Semiring.add_zero]
  refine ⟨_,(((Runs.atom _ (.load 1 0)).seq (Runs.atom _ (.store 2 1))).seq
    (Runs.atom _ (.inc 0))).seq ((Runs.atom _ (.inc 2)).seq (Runs.atom _ (.inc 5))),
    rfl,rfl,rfl,?_,?_,?_,?_⟩
  · intro j hj
    simp [act,setF,setI,put,hj.1,hj.2.1,hj.2.2]
  · simp [act,setF,setI,put,show 0≠x.ix 2 by omega,zero]
  · intro j lo hi
    simp [act,setF,setI,put,show j≠x.ix 2 by omega,show j≠1 by omega]
  intro i hi
  simp [act,setF,setI,put,show i=0 by omega,zero,Semiring.add_zero]

omit [DecidableEq F] in
theorem Piece.step {z : Tape F} (s : Piece x copy k y) (a : Piece y copy 1 z)
    (pos : 2≤x.ix 2) (safe : copy=true → 2≤x.ix 0 ∧ x.ix 0+k < x.ix 2) :
    Piece x copy (k+1) z := by
  refine ⟨?_,?_,?_,fun j hj => (a.fixed j hj).trans (s.fixed j hj),a.zero,?_,?_⟩
  · rw [a.src,s.src]
    cases copy <;> simp [Nat.add_assoc]
  · rw [a.dest,s.dest,Nat.add_assoc]
  · rw [a.col,s.col,Nat.add_assoc]
  · intro j lo hi
    exact (a.stable j lo (by rw [s.dest];omega)).trans (s.stable j lo hi)
  intro i hi
  by_cases e : i=k
  · subst i
    rw [←s.dest,←Nat.add_zero (y.ix 2),a.data 0 (by decide)]
    cases copy
    · rfl
    obtain ⟨lo,lt⟩ := safe rfl
    simp only [if_true,Nat.add_zero,s.src,s.stable _ (by omega : 2≤x.ix 0+k) lt]
  rw [a.stable _ (by omega) (by rw [s.dest];omega)]
  exact s.data i (by omega)

theorem fill (copy : Bool) (zero : x.mem 0 = 0) (pos : 2≤x.ix 2)
    (safe : copy=true → 2≤x.ix 0 ∧ x.ix 0+n≤x.ix 2)
    (stable : free stop) (dim : x.ix stop = x.ix 5+n) :
    ∃ y, Runs (interval copy stop) x y (n*7+1) ∧ Piece x copy n y := by
  apply iterate (k:=5) (Piece x copy) (initial _ zero)
  · intro k lt y s
    obtain ⟨z,f,a⟩ := single copy y (by rw [s.dest];omega) s.zero
    refine ⟨by rw [s.col,s.fixed _ stable,dim];omega,z,f,s.step a pos ?_⟩
    intro eq
    obtain ⟨lo,hi⟩ := safe eq
    exact ⟨lo,by omega⟩
  intro y s
  rw [s.fixed _ stable,s.col,dim];exact Nat.le_refl _

#print axioms initial
#print axioms single
#print axioms Piece.step
#print axioms fill
end RollFill
