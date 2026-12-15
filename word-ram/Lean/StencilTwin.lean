import StencilClipBuild
import StencilClipSpec
import ParityInstall
import PortClipVacant
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The installed gate has pre-pivot row p.col, column p.row. These
are TWO rank writes, with no divisions. Both unit axes are signed
negatively, cancelling the signs of the directly streamed copies. -/
namespace StencilTwin
open Lean.Grind ParityPeelPass ParityInstall
open FiveStore (Store Mat eval dense Op)
open StencilClipSpec (agrees fresh)
open PortClipVacant (Zero)
variable {F : Type} [Field F] {A M : Mat F} {H : Nat→Bool}
  {p : Gate Nat} {a : Tags Nat} {m : Nat→Nat} {R C U : List Nat}
  {i j : Nat}

def vec (A : Mat F) (H : Nat→Bool) (col right : Bool) (d t i : Nat) : F :=
  if col=right then if i=t then -1 else 0
  else if H i=col then -(if right then A d i else A i d) else 0

def op (A : Mat F) (H : Nat→Bool) (col : Bool) (d t : Nat) : Op F :=
  .rank (vec A H col false d t) (vec A H col true d t)

def row (a : Tags Nat) (A : Mat F) (p : Gate Nat) :=
  op A p.mark false (a.src p.row) p.col

def column (a : Tags Nat) (m : Nat→Nat) (A : Mat F) (p : Gate Nat) :=
  op A p.mark true (m (a.src p.row)) p.row

theorem exact (z : fresh A p.col p.row) :
    let B := dense A (row a A p)
    dense B (column a m B p) = write a m A p := by
  dsimp only
  funext i j
  by_cases hi : i=p.col
  · subst i
    simp only [row,column,op,vec,dense,write,z.1,p.mc,Bool.false_eq_true,↓reduceIte]
    grind
  by_cases hj : j=p.row
  · subst j
    simp only [row,column,op,vec,dense,write,hi,z.2,p.mr,Bool.false_eq_true,↓reduceIte]
    grind
  simp only [row,column,op,vec,dense,write,hi,hj,Bool.false_eq_true,↓reduceIte]
  grind

theorem keep (z : fresh A i j) (l : i≠p.col) (r : j≠p.row) :
    fresh (write a m A p) i j := by
  constructor
  · intro k
    simp only [write,if_neg l,z.1,ite_self]
  intro k
  simp only [write,if_neg r,z.2,ite_self]

theorem quiet (z : Zero A U) (free : ∀ k∈U, ∀ i, PortClipVacant.Pair k i →
    i≠p.row ∧ i≠p.col) : Zero (write a m A p) U := by
  intro k h i b
  exact keep (z k h i b) (free k h i b).2 (free k h i b).1

theorem lift (e : agrees M A R C) (d : a.src p.row∈R) (r : m (a.src p.row)∈C) :
    agrees (write a m M p) (write a m A p) (p.col::R) (p.row::C) := by
  intro i hi j hj
  rcases List.mem_cons.mp hi with rfl|hi
  · rcases List.mem_cons.mp hj with rfl|hj
    · simp [write,p.mr]
    simp [write,e _ d _ hj]
  rcases List.mem_cons.mp hj with rfl|hj
  · simp [write,p.mr,e _ hi _ r]
  simp [write,e _ d _ hj,e _ hi _ r,e _ hi _ hj]

theorem all {ys : List (Gate Nat)} (e : agrees M A R C)
    (d : ∀ p∈ys, a.src p.row∈R) (r : ∀ p∈ys,m (a.src p.row)∈C) :
    agrees (build a m M ys) (build a m A ys) (R++ys.map Gate.col) (C++ys.map Gate.row) := by
  induction ys generalizing A M R C with
  | nil => simpa [build] using e
  | cons p ps ih =>
    have k := ih (lift e (d p List.mem_cons_self) (r p List.mem_cons_self))
      (fun q h=>List.mem_cons_of_mem _ (d q (List.mem_cons_of_mem _ h)))
      (fun q h=>List.mem_cons_of_mem _ (r q (List.mem_cons_of_mem _ h)))
    intro i hi j hj
    apply k
    · simp only [List.mem_append,List.map_cons,List.mem_cons] at hi ⊢;grind
    simp only [List.mem_append,List.map_cons,List.mem_cons] at hj ⊢;grind

variable [DecidableEq F] {s z y : Store F} {w : Nat}
theorem tick (zero : fresh (eval s) p.col p.row)
    (one : FiveStoreBudget.tick w s (row a (eval s) p)=some (y,i))
    (two : FiveStoreBudget.tick w y (column a m (eval y) p)=some (z,j)) :
    eval z=write a m (eval s) p := by
  rw [(FiveStoreBudget.tick_spec two).1,(FiveStoreBudget.tick_spec one).1]
  exact StencilTwin.exact zero

#print axioms exact
#print axioms quiet
#print axioms all
#print axioms tick
end StencilTwin

