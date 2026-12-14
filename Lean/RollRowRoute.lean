import RollLayoutCode
import RollKernel
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Register convention for two rectangular, row-major input matrices.
Header 0..1 holds [left start, left limit), 2 the allocation pointer,
3 the depth, and 4..5 the right interval. The intervals may be far apart.
All scalar data past the reserved scalar scratch and below the current
allocation pointer stay intact. There are no implicit register moves.
-/
namespace RollRowRoute
open Lean.Grind ParityMachine RollCode RollBlocks TensorBlocks

def bank (t : Table) := 15+RollRoute.base t
def fence (t : Table) := bank t+5

theorem safe (t : Table) : 15≤bank t ∧ RollRoute.base t+4≤bank t := by
  unfold bank;omega

theorem floor (t : Table) : 2 ≤ RollRoute.reserve t := by
  have positive := areaPos t
  have h := RollRoute.scratch t false
  unfold RollScalar.limit at h
  omega

def openFirst (d : Nat) :=
  .atom .zero ;;ₛ .atom (.mov d 3) ;;ₛ .atom (.mov (d+1) 4) ;;ₛ
    .atom (.mov (d+2) 5) ;;ₛ .atom (.mov 10 3)

def openSecond (d : Nat) :=
  .atom (.mov (d+3) 0) ;;ₛ .atom (.mov (d+4) 1) ;;ₛ
    .atom (.mov 0 (d+1)) ;;ₛ .atom (.mov 1 (d+2)) ;;ₛ .atom (.mov 10 d)

def openMatrix (d base : Nat) :=
  .atom (.mov base 0) ;;ₛ .atom (.mov (base+1) 1) ;;ₛ
    .atom (.mov 0 (d+3)) ;;ₛ .atom (.mov 1 (d+4)) ;;ₛ .atom (.mov 3 d)

def openLast (d : Nat) := .atom .zero ;;ₛ .atom (.mov 10 d)

variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F} {t : Table} {d b : Nat}

structure First (x y : Tape F) (d : Nat) : Prop where
  zero : y.mem 0 = 0
  lo : y.ix 0 = x.ix 0
  hi : y.ix 1 = x.ix 1
  free : y.ix 2 = x.ix 2
  height : y.ix 10 = x.ix 3
  saved : y.ix d = x.ix 3
  right : y.ix (d+1) = x.ix 4
  endPtr : y.ix (d+2) = x.ix 5
  high : ∀ i, d+5 ≤ i → y.ix i=x.ix i
  mem : ∀ i, 2≤i → y.mem i=x.mem i

theorem first (x : Tape F) (lo : 15≤d) : ∃ y, Runs (openFirst d) x y 5 ∧ First x y d := by
  refine ⟨_,(Runs.atom _ .zero).seq ((Runs.atom _ (.mov d 3)).seq
    ((Runs.atom _ (.mov (d+1) 4)).seq ((Runs.atom _ (.mov (d+2) 5)).seq
      (Runs.atom _ (.mov 10 3))))),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [act,setI,setF,put,if_true]
    intros
    grind

structure Second (x y : Tape F) (d : Nat) : Prop where
  lo : y.ix 0 = x.ix (d+1)
  hi : y.ix 1 = x.ix (d+2)
  free : y.ix 2 = x.ix 2
  height : y.ix 10 = x.ix d
  saved : y.ix d = x.ix d
  left : y.ix (d+3) = x.ix 0
  endPtr : y.ix (d+4) = x.ix 1
  high : ∀ i, d+5 ≤ i → y.ix i=x.ix i
  mem : y.mem=x.mem

theorem second (x : Tape F) (lo : 15≤d) : ∃ y, Runs (openSecond d) x y 5 ∧ Second x y d := by
  refine ⟨_,(Runs.atom _ (.mov (d+3) 0)).seq ((Runs.atom _ (.mov (d+4) 1)).seq
    ((Runs.atom _ (.mov 0 (d+1))).seq ((Runs.atom _ (.mov 1 (d+2))).seq
      (Runs.atom _ (.mov 10 d))))),?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  all_goals
    simp only [act,setI,put,if_true]
    intros
    grind

structure Third (x y : Tape F) (d b : Nat) : Prop where
  lo : y.ix 0 = x.ix (d+3)
  hi : y.ix 1 = x.ix (d+4)
  free : y.ix 2 = x.ix 2
  height : y.ix 3 = x.ix d
  saved : y.ix d = x.ix d
  right : y.ix b = x.ix 0
  endPtr : y.ix (b+1) = x.ix 1
  high : ∀ i, d+5 ≤ i → y.ix i=x.ix i
  mem : y.mem=x.mem

theorem third (x : Tape F) (lo : 7≤b) (safe : b+4≤d) :
    ∃ y, Runs (openMatrix d b) x y 5 ∧ Third x y d b := by
  refine ⟨_,(Runs.atom _ (.mov b 0)).seq ((Runs.atom _ (.mov (b+1) 1)).seq
    ((Runs.atom _ (.mov 0 (d+3))).seq ((Runs.atom _ (.mov 1 (d+4))).seq
      (Runs.atom _ (.mov 3 d))))),?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  all_goals
    simp only [act,setI,put,if_true]
    intros
    grind

structure Last (x y : Tape F) (d : Nat) : Prop where
  zero : y.mem 0 = 0
  lo : y.ix 0 = x.ix 0
  hi : y.ix 1 = x.ix 1
  free : y.ix 2 = x.ix 2
  height : y.ix 10 = x.ix d
  high : ∀ i, d+5 ≤ i → y.ix i=x.ix i
  mem : ∀ i, 2≤i → y.mem i=x.mem i

theorem last (x : Tape F) (lo : 15≤d) : ∃ y, Runs (openLast d) x y 2 ∧ Last x y d := by
  refine ⟨_,(Runs.atom _ .zero).seq (Runs.atom _ (.mov 10 d)),?_,rfl,rfl,rfl,rfl,?_,?_⟩
  all_goals
    simp only [act,setI,setF,put,if_true]
    intros
    grind

#print axioms first
#print axioms second
#print axioms third
#print axioms last
end RollRowRoute
