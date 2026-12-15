import RollLoops
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Unary, fixed-operand multiplication and multiply-add on index registers.
All instructions, including the back edge, are charged. Register 4 is
the iteration counter; multiplying in place additionally uses register 5.
-/
namespace RollTally
open Lean.Grind ParityMachine RollCode RollLoops
variable {F : Type} [Field F] [DecidableEq F]
  {x y : Tape F} {d s m : Nat}

def tick (d m : Nat) := bump d m ;;ₛ .atom (.inc 4)
def tally (d s m : Nat) := .atom (.set 4 0) ;;ₛ .loop 4 s (tick d m)

structure Tallying (x : Tape F) (d m i : Nat) (y : Tape F) : Prop where
  acc : y.ix d = x.ix d+i*m
  cursor : y.ix 4 = i
  fixed : ∀ j, j ≠ 4 → j ≠ d → y.ix j = x.ix j
  mem : y.mem = x.mem

theorem run (x : Tape F) (hd : d ≠ 4) (hs : s ≠ 4) (ne : s ≠ d) (m : Nat) :
    ∃ y, Runs (tally d s m) x y (x.ix s*(m+3)+2) ∧ Tallying x d m (x.ix s) y := by
  let z := act x (.set 4 0)
  have init : Tallying x d m 0 z := by
    refine ⟨?_,rfl,?_,rfl⟩
    · simp [z,act,setI,put,hd]
    intro j h _
    simp [z,act,setI,put,h]
  have step (i : Nat) (lt : i < x.ix s) (w : Tape F) (a : Tallying x d m i w) :
      w.ix 4 < w.ix s ∧ ∃ y, Runs (tick d m) w y (m+1) ∧ Tallying x d m (i+1) y := by
    refine ⟨by rw [a.cursor,a.fixed _ hs ne];exact lt,_,
      (incs w d m).seq (Runs.atom _ _),?_,?_,?_,a.mem⟩
    · simp [act,setI,put,hd,a.acc,Nat.succ_mul,Nat.add_assoc]
    · simp [act,setI,put,Ne.symm hd,a.cursor]
    intro j h k
    simp [act,setI,put,h,k,a.fixed j h k]
  obtain ⟨y,g,r⟩ := iterate (i:=4) (j:=s) (n:=x.ix s) (body:=tick d m)
    (Tallying x d m) init step (fun w a => by rw [a.fixed _ hs ne,a.cursor];exact Nat.le_refl _)
  exact ⟨y,((Runs.atom _ _).seq g).mono (by rw [Nat.add_assoc m];omega),r⟩

def boost (d m : Nat) :=
  (.atom (.mov 5 d) ;;ₛ .atom (.set d 0)) ;;ₛ tally d 5 m

structure Boosted (x : Tape F) (d m : Nat) (y : Tape F) : Prop where
  acc : y.ix d = x.ix d*m
  fixed : ∀ j, j ≠ 4 → j ≠ 5 → j ≠ d → y.ix j = x.ix j
  mem : y.mem = x.mem

theorem grow (x : Tape F) (hd : d ≠ 4) (ne : 5 ≠ d) (m : Nat) :
    ∃ y, Runs (boost d m) x y (x.ix d*(m+3)+4) ∧ Boosted x d m y := by
  let z := act (act x (.mov 5 d)) (.set d 0)
  have mark : z.ix 5 = x.ix d := by simp [z,act,setI,put,ne]
  obtain ⟨y,g,r⟩ := run z hd (by decide : 5 ≠ 4) ne m
  refine ⟨y,(((Runs.atom _ _).seq (Runs.atom _ _)).seq g).mono (by rw [mark];omega),?_,?_,r.mem⟩
  · rw [r.acc,mark]
    simp [z,act,setI,put]
  intro j h k l
  rw [r.fixed j h l]
  simp [z,act,setI,put,k,l]

#print axioms run
#print axioms grow
end RollTally
