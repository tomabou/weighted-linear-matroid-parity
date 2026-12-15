import Std

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
§§1,6–7. Integer arithmetic for the deterministic rectangular algorithm.
All dimensions, charges and powers are natural numbers. The hypotheses
on the two kernels concern their actual prices, not their names.
-/
namespace FiveBound

/-- The least nonnegative integer b such that n ≤ b². The update for
n+1 only needs to test the preceding width and possibly add one. -/
def width : Nat → Nat
  | 0 => 0
  | n+1 =>
    let b := width n
    if n+1 ≤ b^2 then b else b+1

theorem width_iff {n b : Nat} : width n ≤ b ↔ n ≤ b^2 := by
  induction n generalizing b with
  | zero => simp [width]
  | succ n ih =>
    have base := (ih (b:=width n)).mp (Nat.le_refl _)
    have next : n+1 ≤ (width n+1)^2 := by
      have := Nat.pow_lt_pow_left (Nat.lt_succ_self (width n)) (by decide : 2 ≠ 0)
      exact Nat.lt_of_le_of_lt base this
    rw [width]
    split
    next h =>
      exact ⟨fun le => Nat.le_trans h (Nat.pow_le_pow_left le 2),
        fun le => (ih (b:=b)).mpr (by omega)⟩
    next h =>
      refine ⟨fun le => Nat.le_trans next (Nat.pow_le_pow_left le 2),?_⟩
      intro le
      apply Nat.lt_of_not_ge
      intro small
      exact h (Nat.le_trans le (Nat.pow_le_pow_left small 2))

theorem width_cover (n : Nat) : n ≤ width n ^ 2 :=
  width_iff.mp (Nat.le_refl _)

theorem width_pos {n : Nat} (hn : 0 < n) : 0 < width n := by
  have h := width_cover n
  by_cases e : width n = 0
  · rw [e] at h
    have : n ≤ 0 := h
    omega
  exact Nat.pos_of_ne_zero e

theorem width_le {n : Nat} (_hn : 0 < n) : width n ≤ n :=
  width_iff.mpr (Nat.le_self_pow (by decide) _)

theorem width_strict {n : Nat} (hn : 0 < n) : (width n - 1)^2 < n := by
  have h := width_pos hn
  apply Nat.lt_of_not_ge
  intro le
  have := width_iff.mpr le
  omega

theorem rounded {n : Nat} (hn : 0 < n) : width n ^ 2 ≤ 2^2 * n := by
  by_cases h : width n ≤ 1
  · exact Nat.le_trans (Nat.pow_le_pow_left (Nat.le_trans h (by decide : 1 ≤ 2)) 2)
      (Nat.le_mul_of_pos_right _ hn)
  apply Nat.le_trans (Nat.pow_le_pow_left (show width n ≤ 2*(width n-1) by omega) 2)
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.le_of_lt (width_strict hn))

theorem batches {n : Nat} (hn : 0 < n) : 1 + n / width n ≤ 2 * width n := by
  have a := width_pos hn
  have b := width_cover n
  rw [Nat.pow_two] at b
  have h := Nat.le_of_mul_le_mul_right
    (Nat.le_trans (Nat.div_mul_le_self _ _) b) a
  omega

/-- One augmentation period, including the rectangular rebuilds and
one square operation. R and S are the two kernel charges. -/
def phase (n b R S : Nat) := n^2*b + (1+n/b)*R + S

def Subpoly (L : Nat → Nat) : Prop :=
  ∀ q : Nat, 0 < q → ∃ C : Nat, 0 < C ∧
    ∀ n : Nat, 0 < n → (L n)^q ≤ C^q * n

structure Rates (L R S : Nat → Nat) : Prop where
  pos : ∀ n, 0 < n → 0 < L n
  small : Subpoly L
  rect : ∀ n, 0 < n → R n ≤ n^2 * L n
  square : ∀ n, 0 < n → S n ≤ n^2 * width n * L n

theorem priced {n L R S : Nat} (hn : 0 < n) (hl : 0 < L)
    (rect : R ≤ n^2*L) (square : S ≤ n^2*width n*L) :
    phase n (width n) R S ≤ 4*(n^2*width n*L) := by
  have ha := Nat.le_mul_of_pos_right (n^2*width n) hl
  have hb := Nat.mul_le_mul (batches hn) rect
  have eq : 2*width n*(n^2*L) = 2*(n^2*width n*L) := by
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  rw [eq] at hb
  unfold phase
  omega

theorem base_power {n : Nat} (hn : 0 < n) (k : Nat) :
    (n^2*width n)^(2*k) ≤ 2^(2*k) * n^(5*k) := by
  have h : (n^2*width n)^2 ≤ 2^2*n^5 := by
    rw [Nat.mul_pow]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (rounded hn))
    rw [←Nat.pow_mul,show 2*2 = 4 by decide,Nat.pow_succ n 4]
    exact Nat.le_of_eq (by simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm])
  rw [Nat.pow_mul,Nat.pow_mul 2,Nat.pow_mul n 5,←Nat.mul_pow]
  exact Nat.pow_le_pow_left h k

/-- One fixed exponent only needs kernel witnesses at that precision.
The same overhead L may occur both inside the kernels and outside the
period. Charging each occurrence at power 2k accounts for the two extra
powers of n. -/
theorem at_precision {n m t R S L c k C : Nat} (hn : 0 < n) (hl : 0 < L)
    (rect : R ≤ n^2*L) (square : S ≤ n^2*width n*L)
    (small : L^(2*k) ≤ C^(2*k)*n)
    (bill : t ≤ c*m*L*phase n (width n) R S) :
    t^(2*k) ≤ ((4*c*2*C^2)*m)^(2*k) * n^(5*k+2) := by
  have h : t ≤ (4*c*m)*(n^2*width n)*(L*L) := by
    apply Nat.le_trans bill
    apply Nat.le_trans (Nat.mul_le_mul_left _ (priced hn hl rect square))
    exact Nat.le_of_eq (by simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm])
  apply Nat.le_trans (Nat.pow_le_pow_left h _)
  rw [Nat.mul_pow,Nat.mul_pow (4*c*m),Nat.mul_pow L]
  apply Nat.le_trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (base_power hn k)) (Nat.mul_le_mul small small))
  rw [Nat.pow_add n (5*k),Nat.pow_two n,Nat.pow_two C]
  exact Nat.le_of_eq (by simp only [Nat.mul_pow,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm])

variable {L R S : Nat → Nat}

theorem power_const (h : Rates L R S) (c k : Nat) (hk : 0 < k) :
    ∃ A : Nat, 0 < A ∧ ∀ (m n t : Nat), 0 < n →
      t ≤ c*m*L n*phase n (width n) (R n) (S n) →
      t^(2*k) ≤ (A*m)^(2*k)*n^(5*k+2) := by
  obtain ⟨C,hC,small⟩ := h.small (2*k) (by omega)
  refine ⟨4*(c+1)*2*C^2,Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos c)) (by decide)) (Nat.pow_pos hC),?_⟩
  intro m n t hn bill
  exact at_precision hn (h.pos _ hn) (h.rect _ hn) (h.square _ hn) (small _ hn)
    (Nat.le_trans bill (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.le_succ _)))))

theorem power (h : Rates L R S) (k : Nat) (hk : 0 < k) :
    ∃ A : Nat, 0 < A ∧ ∀ (m n t : Nat), 0 < n →
      t ≤ m*L n*phase n (width n) (R n) (S n) →
      t^(2*k) ≤ (A*m)^(2*k)*n^(5*k+2) := by
  simpa only [Nat.one_mul] using power_const h 1 k hk

#print axioms width_iff
#print axioms width_cover
#print axioms width_pos
#print axioms width_le
#print axioms width_strict
#print axioms rounded
#print axioms batches
#print axioms priced
#print axioms base_power
#print axioms at_precision
#print axioms power_const
#print axioms power
end FiveBound
