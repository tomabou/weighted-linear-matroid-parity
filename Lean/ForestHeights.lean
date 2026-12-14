import ForestDigits
import ForestSidon

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
# Cross-unit tightness from perturbed heights

The terminal restrictions of the forest and the half-integral encoding
of the same senders suffice. A common tightness threshold may be nonzero.
An inlet need not itself be a sender.
-/
namespace ForestHeights
open Lean.Grind ParityCode ParityPrice

variable {V K D P : Type} [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] {sc : Scalars P} {price : V → Lex P}
  (m : ForestSidon.Model V K D) (h : ForestDigits.Data sc m.digit price)
  {a b c d : V} {target inlet : Lex P}

include m h

theorem injective (eq : price a = price b) : a = b :=
  ForestSidon.injective m (h.single eq)

theorem sidon (l : m.unit a ≠ m.unit b) (r : m.unit c ≠ m.unit d)
    (eq : price a + price b = price c + price d) :
    a = c ∧ b = d ∨ a = d ∧ b = c :=
  ForestSidon.sidon m l r (h.pair eq)

theorem inlet_unique (left : price a + inlet = target) (right : price b + inlet = target) :
    a = b := by
  apply injective m h
  grind

theorem tight_unique (l : m.unit a ≠ m.unit b) (r : m.unit c ≠ m.unit d)
    (left : price a + price b = target) (right : price c + price d = target) :
    a = c ∧ b = d ∨ a = d ∧ b = c :=
  sidon m h l r (left.trans right.symm)

theorem edge_unique {edge : V → V → Prop}
    (tight : ∀ x y, m.unit x ≠ m.unit y → edge x y → price x + price y = target)
    (l : m.unit a ≠ m.unit b) (r : m.unit c ≠ m.unit d)
    (left : edge a b) (right : edge c d) : a = c ∧ b = d ∨ a = d ∧ b = c :=
  tight_unique m h l r (tight a b l left) (tight c d r right)

#print axioms injective
#print axioms sidon
#print axioms inlet_unique
#print axioms tight_unique
#print axioms edge_unique
end ForestHeights
