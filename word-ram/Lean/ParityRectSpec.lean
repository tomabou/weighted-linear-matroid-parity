import ParityCode

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ParityRectSpec
open Lean.Grind ParityCode
variable {F P : Type} [Field F] [DecidableEq F] [LE P] [DecidableLE P]

def det (u : Input F P) (i : Nat) :=
  u.a 0 (2*i) * u.a 1 (2*i+1) - u.a 0 (2*i+1) * u.a 1 (2*i)

def take (u : Input F P) (i : Nat) (acc : Option Nat) : Option Nat :=
  if det u i = 0 then acc else
    match acc with
    | none => some i
    | some j => if u.weight i ≤ u.weight j then some i else some j

def scan (u : Input F P) : Nat → Option Nat → Option Nat
  | 0, a => a
  | n+1,a => take u n (scan u n a)

def out (a : Option Nat) : Answer := a.map (fun i => [pair i])

omit [Field F] [DecidableEq F] [LE P] [DecidableLE P] in
theorem answer (i : Nat) : out (some i) = some [pair i] := rfl

#print axioms answer
end ParityRectSpec
