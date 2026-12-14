import Std

/-!
Dependency-light common language for the tensor rank witness.
Only integer equations and natural powers occur here. The order of
dimensions is outer, outer, middle, as in the upstream Rank predicate.
-/
namespace TensorSeed

structure Wires (d b r : Nat) where
  left : Fin r → (Nat × Nat) → Int
  right : Fin r → (Nat × Nat) → Int
  out : Fin r → (Nat × Nat) → Int
  invariant : ∀ x y z : Nat × Nat, x.1 < d → x.2 < b → y.1 < b → y.2 < d →
    z.1 < d → z.2 < d →
    (List.ofFn (fun i => left i x * right i y * out i z)).sum =
      if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then 1 else 0

/-- a=2 for a rectangle, a=1 for a square. -/
def Seeds (a q e : Nat) : Prop :=
  ∀ B : Nat, ∃ b r : Nat, 1 < b ∧ B ≤ b ∧
    Nonempty (Wires (b^a) b r) ∧ r^(q*2) ≤ (b^a)^(2*e-1)

def Both (k : Nat) := Seeds 2 (2*k) (4*k+1) ∧ Seeds 1 (4*k) (9*k+2)

end TensorSeed
