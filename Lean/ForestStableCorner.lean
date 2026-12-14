import ForestCorner

/-! A possibly nonzero shear across an old child cannot erase its
parent edge under the two-by-two corner criterion, in either orientation.
The pivot is always a *new* physical pair. -/
namespace ForestLine.Executable.Shelf
open Lean.Grind ParityInsert ParityProjection
variable {F : Type} [Field F] {s : Shelf F} {d : Clip} {z i j : Nat}

theorem cornerResidual {u v w p : F} (nz : p ≠ 0) (det : p*u ≠ v*w) :
    u - v / p * w ≠ 0 ∧ u - w * (v / p) ≠ 0 := by
  have hp := Field.mul_inv_cancel nz
  rw [Field.div_eq_mul_inv]
  have a : p * (v * p⁻¹ * w) = v * w := by
    calc
      _ = (p * p⁻¹) * (v * w) := by grind
      _ = v * w := by rw [hp]; grind
  constructor <;> intro e <;> apply det
  · have eq : u = v * p⁻¹ * w := by grind
    rw [eq,a]
  have eq : u = v * p⁻¹ * w := by grind
  rw [eq,a]

theorem cornerTouch (v : s.Sparse) (fresh : s.Fresh d) (stem : d.stem = some z)
    (inside : d.inside i = true) (outside : d.inside j = false)
    (old : Touch s.M i j) (gate : Touch s.M z d.gate)
    (pair : Touch s.M j d.gate) (pivot : Touch s.M z i)
    (det : cross s.M z d.gate * cross s.M i j ≠ cross s.M z i * cross s.M d.gate j) :
    Touch (s.applyClip d).M i j := by
  have ⟨_,ib⟩ := freed fresh (places v old).1
  have ⟨jt,_⟩ := freed fresh (places v old).2
  rw [applyClip,stem]
  dsimp only
  rcases gate with h|h
  · obtain ⟨zr,gc⟩ := v.2 _ _ h
    have ji := pair.resolve_right (fun p => noCross v (v.2 _ _ p).1 gc)
    have jr := (v.2 _ _ ji).1
    rw [cross_swap _ i j,cross_swap _ d.gate j,
      cross_row v zr,cross_row v jr,cross_row v zr,cross_row v jr] at det
    rw [ite_eq_left zr]
    right
    simpa only [prepare,create,Bool.false_eq_true,↓reduceIte,border,ite_eq_right jt,
      ite_eq_right ib,alpha,external,outside,inside] using (cornerResidual h det).1
  obtain ⟨gr,zc⟩ := v.2 _ _ h
  have iz := pivot.resolve_left (fun p => noCross v (v.2 _ _ p).1 zc)
  have ir := (v.2 _ _ iz).1
  rw [cross_swap _ z d.gate,cross_swap _ z i,
    cross_row v gr,cross_row v ir,cross_row v ir,cross_row v gr] at det
  have neg : z ∉ s.rows := fun m => noCross v m zc
  rw [ite_eq_right neg]
  left
  simpa only [prepare,create,Bool.false_eq_true,↓reduceIte,border,ite_eq_right ib,
    ite_eq_right jt,alpha,external,outside,inside,turn] using (cornerResidual h det).2

#print axioms cornerResidual
#print axioms cornerTouch
end ForestLine.Executable.Shelf
