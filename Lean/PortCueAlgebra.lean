import PortArmSwept

/-! Two sparse singleton edits commute on the *literal* FiveStore
when neither target occurs among the other's three operands.
This covers a shared donor and opposite orientations. -/
namespace PortCue
open Lean.Grind FiveStore
open PortChart.Exit.Sweeper (Cue Plays)
set_option maxHeartbeats 1300000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false
variable {F : Type} {a b e : Cue} {s u v z : Store F} {i j r d : Nat}

structure Avoid (a b : Cue) : Prop where
  donor : a.target ≠ b.donor
  stem : a.target ≠ b.stem
  target : a.target ≠ b.target

variable [Field F]

def impulse (e : Cue) (α : F) (i : Nat) := if i=e.target then α else 0

def insert (s : Store F) (e : Cue) (α : F) :=
  if e.column then cols s e.donor [e.target] (impulse e α)
  else rows s e.donor [e.target] (impulse e α)

def change (e : Cue) (α : F) (p : Vec F×Vec F) :=
  if e.column then (p.1,shift e.donor (impulse e α) p.2)
  else (shift e.donor (impulse e α) p.1,p.2)

theorem moved (α : F) (g : Vec F) (ne : i≠e.target) :
    shift e.donor (impulse e α) g i=g i := by
  simp only [shift,impulse,ite_eq_right ne];grind

theorem shifts (x : Avoid a b) (y : Avoid b a) (α β : F) (g : Vec F) :
    shift b.donor (impulse b β) (shift a.donor (impulse a α) g)=
    shift a.donor (impulse a α) (shift b.donor (impulse b β) g) := by
  funext i
  unfold shift
  simp only [impulse,ite_eq_right x.donor.symm,ite_eq_right y.donor.symm]
  grind

theorem columns (x : Avoid a b) (y : Avoid b a) (α β : F) :
    change b β ∘ change a α=change a α ∘ change b β := by
  funext p
  cases ha : a.column <;> cases hb : b.column <;>
    simp only [Function.comp_apply,change,ha,hb,Bool.false_eq_true,ite_false,ite_true,shifts x y]

theorem pushes (x : Avoid a b) (α β : F) (m : Sparse F) :
    push (push m a.donor [a.target] (impulse a α)) b.donor [b.target] (impulse b β)=
    push (push m b.donor [b.target] (impulse b β)) a.donor [a.target] (impulse a α) := by
  funext i
  have ne := x.target
  simp only [push,List.mem_singleton]
  grind

theorem insertComm (s : Store F) (x : Avoid a b) (y : Avoid b a) (α β : F) :
    insert (insert s a α) b β=insert (insert s b β) a α := by
  have act := congrArg (fun f=>s.uv.map f) (columns x y α β)
  unfold change at act
  cases ha : a.column <;> cases hb : b.column <;>
    simp only [ha,hb,Bool.false_eq_true,ite_false,ite_true] at act <;>
    simp only [insert,ha,hb,Bool.false_eq_true,ite_false,ite_true,rows,cols,List.map_map,
      pushes x α β,act]

def scalar (s : Store F) (e : Cue) :=
  if e.column then -(eval s e.stem e.target)/eval s e.stem e.donor
  else -(eval s e.target e.stem)/eval s e.donor e.stem

def ballot (s : Store F) (e : Cue) :=
  if e.column then Safe s.right e.donor [e.target] ∧ eval s e.stem e.donor≠0
  else Safe s.left e.donor [e.target] ∧ eval s e.donor e.stem≠0

variable [DecidableEq F]

theorem literal :
    step s (e.code F)=some u ↔ ballot s e ∧ u=insert s e (scalar s e) := by
  have row : rowCoeff (eval s) e.donor e.stem [e.target] =
      impulse e (-(eval s e.target e.stem)/eval s e.donor e.stem) := by
    funext i; simp only [rowCoeff,List.mem_singleton,impulse];split <;> grind
  have col : colCoeff (eval s) e.donor e.stem [e.target] =
      impulse e (-(eval s e.stem e.target)/eval s e.stem e.donor) := by
    funext i; simp only [colCoeff,List.mem_singleton,impulse];split <;> grind
  cases h : e.column <;>
    simp only [Cue.code,StencilGraft.op,step,h,ballot,insert,scalar,Bool.false_eq_true,ite_false,
      ite_true,row,col] <;> split <;> simp only [Option.some.injEq,reduceCtorEq] <;> grind

#print axioms moved
#print axioms shifts
#print axioms columns
#print axioms pushes
#print axioms insertComm
#print axioms literal

end PortCue
