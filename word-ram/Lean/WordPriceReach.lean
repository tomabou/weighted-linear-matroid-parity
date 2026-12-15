import WordPriceSize
import WordSourceWindow
namespace WordSize
open Lean.Grind ParityCode ParityPrice ParityGuard ParityProgressWitness ParityShieldPort
  PortChart.Exit ForestLine.Executable
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false
variable {F P : Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq F] [Field F]
  {sc : Scalars P} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {w : Books P} {mark : Nat → Option Nat}
  {i j k d t B S M A H n : Nat} {δ : Lex P} {π : Axis (Lex P)}

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {z : Frontline F P} {v : Books P} {c : Cutout}

open ParityBud BoardWalk RoundState RoundState.Rotor Reopen
open PortController (span grand)
variable {x y e : Sheet F P} {D E : PortLedger.Record} {bill : Bill}
  {go : Rotor.Ready sc u x} {bs : List Bill} {T : Nat}

open ParityDefect (single)
variable {L : List Nat} {h : Harvest F P} {g : Nat × Nat}
open ParityPriceDigits (count)


open WordRelative.Source
variable {table : TensorBlocks.Table} {W : Nat}

def steps (u : Input F P) := u.m*(32*grand u+1)+1

def maxPrice (u : Input F P) (W : Nat) :=
  let S := Axis.limit u.g W
  let Q := faces u S (steps u)
  highest u S (steps u) (steps u) + 2*grand u*Q + Q + changeBound u S

theorem seeded (re : Reach table sc u x) : Good table sc u (boot table sc u) := by
  obtain ⟨_,_,p⟩ := re
  induction p with
  | start ok _ => exact ok
  | move _ _ _ ih | renew _ _ _ ih => exact ih

def touches (sc : Scalars P) (_u : Input F P) (x : Sheet F P) (B : Nat) :=
  Window (mainAxis sc) B B x.line x.book ∧
  (mainAxis sc).Small B (now x) ∧
  ∀i∈x.line.desk.shelf.axes, (mainAxis sc).Small B
    (height x.book.sets x.book.cs x.book.p x.book.q i)

theorem runBound (big : 4≤u.m) (even : u.m%2=0) (legal : u.Legal)
    (input : Axis.Integers sc u W) (ok : Good table sc u (boot table sc u))
    (run : Run sc u (seed ok).x x t) (le : t≤steps u) :
    Window (mainAxis sc)
      (highest u (Axis.limit u.g W) (steps u) (steps u))
      (faces u (Axis.limit u.g W) (steps u)) x.line x.book ∧
    (mainAxis sc).Small (limit u (Axis.limit u.g W)) (now x) := by
  obtain ⟨p,src,b⟩ := seedWindow big even legal ok input
  obtain ⟨a,c⟩ := run.sized le p src (input.lines even) b
  exact ⟨a.mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _) (Nat.mul_le_mul_right _ le),c⟩

theorem localBound (big : 4≤u.m) (even : u.m%2=0) (legal : u.Legal)
    (input : Axis.Integers sc u W) (re : Reach table sc u x) :
    touches sc u x (maxPrice u W) := by
  have ok := seeded re
  obtain ⟨t,le,r⟩ := re.asRun ok
  obtain ⟨a,b⟩ := runBound big even legal input ok r (by unfold steps;omega)
  obtain ⟨ready,_,_,_,track⟩ := re.authorized
  refine ⟨a.mono ?_ ?_,b.mono ?_,fun i m => (a.price m (tickets ready track)).mono ?_⟩ <;>
    unfold maxPrice changeBound <;> dsimp only <;> omega

theorem restartBound (big : 4≤u.m) (even : u.m%2=0) (legal : u.Legal)
    (input : Axis.Integers sc u W) (re : Reach table sc u x)
    (pay : x.harvest.Restart sc u x.routes) :
    Window (mainAxis sc) (maxPrice u W) (maxPrice u W)
      (x.reenter sc u).line (x.reenter sc u).book ∧
    (mainAxis sc).Small (maxPrice u W) (now (x.reenter sc u)) := by
  have ok := seeded re
  obtain ⟨t,le,r⟩ := re.asRun ok
  obtain ⟨ready,_,_,_,track⟩ := re.authorized
  obtain ⟨a,b⟩ := runBound big even legal input ok (r.renew pay (tickets ready track))
    (by unfold steps;omega)
  refine ⟨a.mono ?_ ?_,b.mono ?_⟩ <;> unfold maxPrice changeBound <;> dsimp only <;> omega

#print axioms localBound
#print axioms restartBound
end WordSize

