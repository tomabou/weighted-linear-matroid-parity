import ForestPhysical

/-!
An explicit interface for the residual arms of an input-driven
contraction. Orient them to keep the first one nonempty.
-/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParitySenderTrack ParityGrowthLift
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}

def idsOf (xs : List Nat) := xs.map (fun x => x/2)
def mouth (z : Result P) (xs : List Nat) := z.forest.gate (xs.headD 0 / 2)
def consumed (i j : Nat) (xs ys : List Nat) (k : Nat) :=
  k ∈ idsOf xs ∨ k ∈ idsOf ys ∨ (i ≠ j ∧ k = i/2)

structure Chosen (w : Certificate u sc t z) (q : Post w)
    (i j x y : Nat) (xs ys : List Nat) : Prop where
  left : Way (newUnits u sc w) i xs x
  right : Way (newUnits u sc w) j ys y
  same : i/2 = j/2
  src : i ≠ j → source t.B (i/2) = true
  order : (x = z.x ∧ y = z.y) ∨ (x = z.y ∧ y = z.x)
  meet : ParityNonzero.edge t.M t.B t.N x y
  tight : z.h x + z.h y = 0
  nonempty : xs ≠ []
  unique : (idsOf xs ++ idsOf ys).Nodup
  away : i/2 ∉ idsOf xs ++ idsOf ys
  lines : ∀ k, q.lines k ↔ consumed i j xs ys k
  parent : q.parent.map axis = if i = j then some i else none
  gate : q.gate = if i = j then some (mouth z xs) else none
  ready : Prepared q
end ForestLine
