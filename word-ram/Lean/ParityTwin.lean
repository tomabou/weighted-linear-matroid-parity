import ParityChain
import ParityBoundary

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
# The one movable boundary coordinate

For each genuine two-arm chain, among all its old ports just the two
entrances can attain equality with the exterior parent. Compare the two
equality-only crossing tables. They agree on every other surviving port,
even off the current tight graph. The remaining coordinate is multiplied
by a nonzero constant. This does not compare a bud with its counterpart.
-/
namespace ParityTwin
open Lean.Grind ParityChain ParityEntrance ParityBud
variable {V L F P K : Type} {E H : V → Prop} {a b r y z : V}
variable [IntModule P] {h : V → P} {Q : V → V → P}

/-- Read the doubled perturbation coordinate of a normalized height.
The parent-dependent constant can be absorbed in the decoder.
At every equality the input to the decoder is the same, namely -h r. -/
def tag (Q : V → V → P) (h : V → P) (r : V) (decode : P → Int) (y : V) :=
  decode (h y - Q r y)

variable {dec : P → Int} (c : Chain E a b L) {root : Int}
  (p : Prices c (tag Q h r dec) root)
  (ha : Q r a = h r + h a) (hb : Q r b = h r + h b)
include p ha hb

theorem only (hy : E y) (eq : Q r y = h r + h y) : y = a ∨ y = b := by
  apply two_only c p hy
  · unfold tag
    rw [ha,eq]
    congr 1
    grind
  · unfold tag
    rw [ha,hb]
    congr 1
    grind

theorem inject {g : V} (chosen : g = a ∨ g = b)
    (hy : E y) (hz : E z) (ey : y ≠ g) (ez : z ≠ g)
    (eq : h y - Q r y = h z - Q r z) : y = z := by
  apply distinct c p hy hz _ _ chosen ey ez
  · exact congrArg dec eq
  · unfold tag
    rw [ha,hb]
    congr 1
    grind

variable [Field F] [DecidableEq P] {A : V → V → F}
theorem common (hy : E y) (na : y ≠ a) (nb : y ≠ b) (g z : V) :
    partialStep Q h A r g z y = A z y := by
  exact if_neg (fun he => (only c p ha hb hy he).elim na nb)

omit p ha hb in
theorem different (t : Chain E a b L) : a ≠ b := by
  intro eq
  have h₁ := t.first.2.2
  have := (congrArg t.left eq).trans t.final.2.2
  rw [this] at h₁
  contradiction

/- The normalized values on the new bud and unique remaining sibling. -/
omit p ha hb in
theorem triangle (pa : pivot Q h A r a) (pb : pivot Q h A r b) (z : V) :
    let α := A r a / A r b
    let β := A r b / A r a
    α * β = 1 ∧
    A z b = β * A z a + partialStep Q h A r a z b ∧
    partialStep Q h A r b z a = -α * partialStep Q h A r a z b := by
  simp only [partialStep,pa.1,pb.1,if_true,schur,Field.div_eq_mul_inv]
  have := Field.mul_inv_cancel pa.2
  have := Field.mul_inv_cancel pb.2
  grind

omit p ha hb in
theorem nonzero_ratio (pa : A r a ≠ 0) (pb : A r b ≠ 0) :
    -(A r a / A r b) ≠ 0 := by
  rw [Field.div_eq_mul_inv]
  have := Field.mul_inv_cancel pb
  grind

/-- None is the one moving slot. Ordinary labels stay put. -/
def label (v : V) : Option V → V
  | none => v
  | some x => x

def weight (u : F) : Option V → F
  | none => u
  | some _ => 1

def Available (E : V → Prop) (a b : V) : Option V → Prop
  | none => True
  | some x => E x ∧ x ≠ a ∧ x ≠ b

variable (pa : A r a ≠ 0) (pb : A r b ≠ 0)
include pa pb

theorem raw (x : Option V) (hx : Available E a b x) (z : V) :
    partialStep Q h A r b z (label a x) =
    weight (-(A r a / A r b)) x * partialStep Q h A r a z (label b x) := by
  cases x with
  | none => exact (triangle (Q:=Q) (h:=h) (A:=A) ⟨ha,pa⟩ ⟨hb,pb⟩ z).2.2
  | some y =>
    have ⟨hy,h1,h2⟩ := hx
    simp only [label,weight,common c p ha hb hy h1 h2]
    grind

variable [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

omit p ha hb pa pb [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem scaled_mask {α u v : F} {i j : V}
    (eq : Q z i = h z + h i ↔ Q z j = h z + h j) (scale : u = α*v) :
    (if Q z i = h z + h i then u else 0) = α*(if Q z j = h z + h j then v else 0) := by
  simp only [eq,scale]
  split <;> grind

/- The additive rectangular identity already supplied by laminarity. -/
omit p pa pb [DecidableEq P] in
theorem both (rect : Rect Q r a z b) : Q z a = h z + h a ↔ Q z b = h z + h b := by
  unfold Rect at rect
  grind

theorem masked (x : Option V) (hx : Available E a b x) (rect : Rect Q r a z b) :
    ParityBoundary.reduced Q h A r b z (label a x) =
    weight (-(A r a / A r b)) x * ParityBoundary.reduced Q h A r a z (label b x) := by
  apply scaled_mask _ (raw c p ha hb pa pb x hx z)
  cases x with
  | none => exact both ha hb rect
  | some => exact Iff.rfl

#print axioms only
#print axioms inject
#print axioms common
#print axioms different
#print axioms triangle
#print axioms nonzero_ratio
#print axioms raw
#print axioms scaled_mask
#print axioms both
#print axioms masked
end ParityTwin
