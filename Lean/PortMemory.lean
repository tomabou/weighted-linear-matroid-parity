import PortGoal

/-!
Storage for the initial represented table. Physical rows use the addresses
0,...,m-1 for their current basis labels root i. Columns use the original,
penalty and start-pair names 0,...,n+3m-1. A start basis column is inactive
(and its storage remains zero), not an extra nonbasis coordinate.
-/
namespace PortController
open Lean.Grind ParityCode ParityMachine ParityRectRun
open SinglePortStart ParityPad ParityLayout ParityBud ParityBridge

variable {F P : Type} {u : Input F P}

def span (u : Input F P) := u.n + 3*u.m
def loc (u : Input F P) (i j : Nat) := i * span u + j

theorem addrUnique {r i s j : Nat} (hs : s < span u) (hj : j < span u)
    (eq : loc u r s = loc u i j) : r=i ∧ s=j := by
  unfold loc at eq
  have h : r=i := by
    rcases Nat.lt_trichotomy r i with h | h | h
    · have l := Nat.mul_le_mul_right (span u) (show r+1 ≤ i by omega)
      rw [Nat.succ_mul] at l
      omega
    · exact h
    · have l := Nat.mul_le_mul_right (span u) (show i+1 ≤ r by omega)
      rw [Nat.succ_mul] at l
      omega
  subst i
  exact ⟨rfl,by omega⟩

variable [Field F]

/-- All untouched future locations are zero; this includes inactive columns. -/
def Fill (u : Input F P) (f : Nat → F) (i j : Nat) : Prop :=
  ∀ r s, s < span u → f (loc u r s) =
    if r < i ∨ r = i ∧ s < j then matrix u r s else 0

variable {f : Nat → F} {i j : Nat}
theorem Fill.begin (h : ∀ a, f a = 0) : Fill u f 0 0 := by
  intro r s _
  simp [h]

theorem Fill.push (h : Fill u f i j) (hj : j < span u) {v : F} (hv : v = matrix u i j) :
    Fill u (ParityMachine.put f (loc u i j) v) i (j+1) := by
  intro r s hs
  unfold ParityMachine.put
  by_cases eq : loc u r s = loc u i j
  · obtain ⟨rfl,rfl⟩ := addrUnique hs hj eq
    simp [hv]
  · rw [ite_eq_right eq,h r s hs]
    have ne : ¬(r = i ∧ s = j) := by
      rintro ⟨rfl,rfl⟩
      exact eq rfl
    simp only [show (r < i ∨ r = i ∧ s < j+1) = (r < i ∨ r = i ∧ s < j) by
      apply propext; omega]

theorem Fill.skip (h : Fill u f i j) (hj : j < span u) (hv : matrix u i j = 0) :
    Fill u f i (j+1) := by
  have eq : ParityMachine.put f (loc u i j) (0:F) = f := by
    funext a
    unfold ParityMachine.put
    split
    next e =>
      subst a
      rw [h i j hj]
      simp
    · rfl
  rw [← eq]
  exact h.push hj hv.symm

theorem Fill.finishRow (h : Fill u f i (u.n+u.m)) :
    Fill u f (i+1) 0 := by
  intro r s hs
  rw [h r s hs]
  by_cases right : u.n+u.m ≤ s
  · have p : matrix u r s = 0 := by
      unfold matrix
      split
      · rw [ite_eq_right (by omega),ite_eq_right (by omega)]
      · rfl
    simp [p]
  · simp only [show (r < i+1 ∨ r = i+1 ∧ s < 0) = (r < i ∨ r = i ∧ s < u.n+u.m) by
      apply propext; omega]

theorem Fill.done (h : Fill u f u.m 0) (hi : i < u.m) (hj : j < span u) :
    f (loc u i j) = matrix u i j := by
  rw [h i j hj,ite_eq_left (.inl hi)]

theorem Fill.table (h : Fill u f u.m 0) (hi : i < u.m) (hj : j < span u)
    (off : j ∉ roots u) : f (loc u i j) = init u (root u i) j := by
  rw [h.done hi hj, initAt u i j hi, augmented]
  split
  · rfl
  next a =>
    have ne : root u i ≠ j := by
      rintro rfl
      exact off (List.mem_map.mpr ⟨_,List.mem_range.mpr hi,rfl⟩)
    rw [ite_eq_right ne,matrix,ite_eq_left hi,ite_eq_right (by omega),ite_eq_right (by omega)]

theorem Fill.inactive (h : Fill u f u.m 0) (hi : i < u.m) (hj : j < u.m) :
    f (loc u i (root u j)) = 0 ∧ f (loc u i (root u j+1)) = 0 := by
  unfold root
  rw [h.done hi (by unfold span; omega),h.done hi (by unfold span; omega)]
  unfold matrix
  rw [ite_eq_left hi,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left hi,
    ite_eq_right (by omega),ite_eq_right (by omega)]
  exact ⟨rfl,rfl⟩

/-- Refer to occupied row names and read the actual memory bank. -/
def reindex (u : Input F P) (f : Nat → F) (x y : Nat) :=
  f (loc u ((x-(u.n+u.m))/2) y)

theorem Fill.represents (h : Fill u f u.m 0) {N : List Nat}
    (names : ∀ y ∈ N, y < span u ∧ y ∉ roots u) :
    Represents (augmented u) u.rows (roots u) N [] [] (reindex u f) (fun _ _ => 0) := by
  have old := initRep u N
  constructor
  · intro _ _ y hy
    contradiction
  · intro x hx
    contradiction
  · intro i hi y hy
    rw [← old.real i hi y hy]
    apply congr_lin
    intro x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    have read : reindex u f (root u r) y = init u (root u r) y := by
      unfold reindex
      rw [show (root u r - (u.n+u.m))/2 = r by unfold root; omega]
      exact h.table (List.mem_range.mp hr) (names y hy).1 (names y hy).2
    simp only [sch, read, mv, lin, List.map_nil, List.sum_nil]

#print axioms Fill.represents
#print axioms Fill.inactive
end PortController

