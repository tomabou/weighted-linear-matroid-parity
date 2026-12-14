import ParityOptimal

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Homogeneous systems over labeled columns. -/
namespace ParityRank
open Lean.Grind
variable {V F : Type} [Field F]

def dot (A : V → V → F) (cols : List V) (c : V → F) (x : V) : F :=
  (cols.map (fun y => A x y * c y)).sum

def Free (A : V → V → F) (rs cs : List V) : Prop :=
  ∀ c : V → F, (∀ x ∈ rs, dot A cs c x = 0) → ∀ y ∈ cs, c y = 0

end ParityRank
