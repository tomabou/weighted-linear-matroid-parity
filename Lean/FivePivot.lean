import FiveGraftBasis
import FiveStoreBudget

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A one-slot dictionary exchange uses a single buffered outer product.
The factors read the pre-exchange pivot column and row. The final
results track diagonal equivalence through that same exchange. -/
namespace FivePivot
open Lean.Grind FiveStore FiveGraft FiveGraftBasis

variable {F : Type} [Field F]

def left (M : Mat F) (x y i : Nat) := (if i=x then 1 else 0) - M i y
def right (M : Mat F) (x y j : Nat) := (M x j + if j=y then 1 else 0) / M x y
def op (M : Mat F) (x y : Nat) : Op F := .rank (left M x y) (right M x y)
def install (s : Store F) (x y : Nat) :=
  augment s (left (eval s) x y) (right (eval s) x y)

variable {M B N : Mat F} {s : Store F} {x y : Nat} {R : List Nat}

theorem exact_dense (h : M x y ≠ 0) : dense M (op M x y) = pivot M x y := by
  funext i j
  have := Field.mul_inv_cancel h
  by_cases hi : i = x <;> by_cases hj : j = y <;>
    simp [op,dense,left,right,pivot,ParityBud.schur,hi,hj,Field.div_eq_mul_inv] <;> grind

theorem install_eq (h : eval s x y ≠ 0) :
    eval (install s x y) = pivot (eval s) x y :=
  (augment_exact s (left (eval s) x y) (right (eval s) x y)).trans (exact_dense h)

theorem basis (d : Dictionary R B N (eval s)) (hx : x ∈ R) (h : eval s x y ≠ 0) :
    Dictionary R (exchangeB B N x y) (exchangeN B N x y) (eval (install s x y)) := by
  rw [install_eq h]
  exact exchange d hx h

theorem run_single [DecidableEq F] (h : eval s x y ≠ 0) :
    run s [op (eval s) x y] = some (install s x y) ∧
    eval (install s x y) = pivot (eval s) x y ∧
    width (install s x y) = width s + 1 ∧
    FiveStoreBudget.adds [op (eval s) x y] = 1 ∧
    FiveStoreBudget.forced [op (eval s) x y] = 0 :=
  ⟨rfl, install_eq h, rfl, rfl, rfl⟩

theorem budget [DecidableEq F] (b : Nat) (h : eval s x y ≠ 0) :
    ∃ t k, FiveStoreBudget.run b s [op (eval s) x y] = some (t,k) ∧
      eval t = pivot (eval s) x y ∧ k*b + width t ≤ width s + 1 ∧ (0 < b → width t < b) := by
  let z := FiveStoreBudget.rotate b (install s x y)
  refine ⟨z.1,z.2,?_,(FiveStoreBudget.rotate_exact b _).trans (install_eq h),
    FiveStoreBudget.rotate_budget b (install s x y), FiveStoreBudget.rotate_width _⟩
  rfl

def scale (M : Mat F) (u v : Vec F) (i j : Nat) := u i * M i j * v j
def after (u v : Vec F) (x y i : Nat) := if i=x then (v y)⁻¹ else u i

variable {u v : Vec F}

theorem nonzero (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) (x y i : Nat) :
    after u v x y i ≠ 0 := by
  unfold after
  have := Field.mul_inv_cancel (hv y)
  have := hu i
  grind

theorem scaled (h : M x y ≠ 0) (hu : u x ≠ 0) (hv : v y ≠ 0) :
    scale M u v x y ≠ 0 ∧
    pivot (scale M u v) x y = scale (pivot M x y) (after u v x y) (after v u y x) := by
  have hn : scale M u v x y ≠ 0 := by unfold scale; grind
  refine ⟨hn,?_⟩
  have := Field.mul_inv_cancel h
  have := Field.mul_inv_cancel hu
  have := Field.mul_inv_cancel hv
  have hp := Field.mul_inv_cancel hn
  unfold scale at hp
  funext i j
  by_cases hi : i=x <;> by_cases hj : j=y <;>
    simp [scale,pivot,after,ParityBud.schur,hi,hj,Field.div_eq_mul_inv] <;> grind

theorem scaled_run [DecidableEq F] (hs : eval s = scale M u v) (h : M x y ≠ 0)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) :
    eval s x y ≠ 0 ∧ run s [op (eval s) x y] = some (install s x y) ∧
    eval (install s x y) = scale (pivot M x y) (after u v x y) (after v u y x) ∧
    (∀ i, after u v x y i ≠ 0) ∧ (∀ j, after v u y x j ≠ 0) := by
  obtain ⟨hn,he⟩ := scaled h (hu x) (hv y)
  have nz : eval s x y ≠ 0 := by rw [hs]; exact hn
  refine ⟨nz,(run_single nz).1,?_,nonzero hu hv x y,nonzero hv hu y x⟩
  rw [install_eq nz,hs,he]

#print axioms exact_dense
#print axioms install_eq
#print axioms basis
#print axioms run_single
#print axioms budget
#print axioms nonzero
#print axioms scaled
#print axioms scaled_run
end FivePivot
