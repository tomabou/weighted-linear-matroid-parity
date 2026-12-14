import ParityInvariantNext
import ParityInvariantWitness

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-! A nonterminal continuation can work with one inverse and one repaired
matrix, for all waiting parents at once. -/
namespace ParityInvariantCarry
open Lean.Grind ParityCode ParityBridge ParityPad ParityUnperturb
  ParityCollision ParityDefect ParityInvariant ParityLoop

variable {F P Q : Type} [Field F] [DecidableEq F]
  [IntModule Q] [LE Q] [LT Q] [DecidableEq Q]
  [IntModule P] [LE P] [DecidableLE P] {u : Input F P}
  {sc : Scalars P} {π : Forget Q P} {B B' : List Nat}
  {z : Collision u B B' Q}

structure Follow (u : Input F P) (sc : Scalars P) (π : Forget Q P) (z : Collision u B B' Q)
    extends ParityInvariantNext.Follow u sc π z where
  automatic : ParityInvariantWitness.All z (ParityInvariantNext.table toFollow) h

def strengthen (w : ParityInvariantNext.Follow u sc π z) : Follow u sc π z :=
  ⟨w,ParityInvariantWitness.build w.waiting⟩

variable [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]

theorem next (h : Trace u sc π z) (base : Basis (matrix u) u.rows B) :
    Nonempty (Follow u sc π z) :=
  (ParityInvariantNext.next h base).elim fun w => ⟨strengthen w⟩

theorem advance (h : Trace u sc π z) (base : Basis (matrix u) u.rows B)
    {r : Prop} (back : Follow u sc π z → 0 < defect B' (lines u) → r) :
    ∃ z' : Collision u B B' Q, (defect B (lines u) = 2 → Last u sc π z') ∧
      (After z' → (Guarded z' → Carried z') → 0 < defect B' (lines u) → r) :=
  ParityInvariantNext.advance h base (fun w => back (strengthen w))

#print axioms next
#print axioms advance
end ParityInvariantCarry
