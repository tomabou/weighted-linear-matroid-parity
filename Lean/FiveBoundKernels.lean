import FiveBoundLogs

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
A separate statement for each requested exponent. In this version
the two kernels and their constants can change with k. The hypotheses
are the powers expressing 2+1/(2k) for rectangles at the actual rounded
width and 9/4+1/(2k) for squares. These are not Lean proofs of a fast
matrix multiplication algorithm.
-/
namespace FiveBoundKernels
open FiveBound

structure At (k : Nat) (R S : Nat → Nat) (C D : Nat) : Prop where
  rect : ∀ n, 0 < n → R n ^ (2*k) ≤ C^(2*k) * n^(4*k+1)
  square : ∀ n, 0 < n → S n ^ (4*k) ≤ D^(4*k) * n^(9*k+2)

variable {R S L : Nat → Nat} {n q r s C D E k : Nat}

theorem rectangular (h : r^(2*k) ≤ C^(2*k) * n^(4*k+1)) :
    r^(2*k) ≤ (C*n^2)^(2*k)*n := by
  rw [Nat.mul_pow,←Nat.pow_mul,show 2*(2*k) = 4*k by omega,Nat.mul_assoc,←Nat.pow_succ]
  exact h

theorem square (h : s^(4*k) ≤ D^(4*k) * n^(9*k+2)) :
    s^(2*k) ≤ (D*(n^2*width n))^(2*k)*n := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [Nat.mul_pow _ n 2,←Nat.pow_mul,←Nat.pow_mul,show 2*k*2 = 4*k by omega]
  apply Nat.le_trans h
  rw [Nat.pow_add n (9*k),←Nat.mul_assoc,Nat.mul_pow]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  have w := Nat.pow_le_pow_left (width_cover n) (2*k)
  rw [←Nat.pow_mul,show 2*(2*k) = 4*k by omega] at w
  rw [Nat.mul_pow,←Nat.pow_mul,show 2*(4*k) = 8*k by omega]
  rw [show 9*k = 8*k+k by omega,Nat.pow_add]
  apply Nat.mul_le_mul_left
  apply Nat.le_trans _ w
  rw [Nat.mul_comm 2 k,Nat.pow_mul]
  exact Nat.le_self_pow (by decide) _

theorem fit {a d : Nat} (hd : 0 < d) : a ≤ d*(a/d+1) := by
  have h := Nat.div_add_mod a d
  have := Nat.mod_lt a hd
  rw [Nat.mul_succ]
  omega

theorem quotient {a d : Nat} (hn : 0 < n) (hd : 0 < d)
    (h : a^q ≤ (C*d)^q*n) : (a/d+1)^q ≤ (max 1 (2*C))^q*n := by
  by_cases small : a < d
  · rw [Nat.div_eq_of_lt small,Nat.zero_add]
    exact Nat.le_trans (Nat.pow_le_pow_left (Nat.le_max_left _ _) _)
      (Nat.le_mul_of_pos_right _ hn)
  have big : (a/d+1)*d ≤ 2*a := by
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self a d
    omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=q) hd)
  rw [←Nat.mul_pow]
  apply Nat.le_trans (Nat.pow_le_pow_left big q)
  rw [Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h)
  have larger := Nat.pow_le_pow_left (Nat.le_max_right 1 (2*C)) q
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right n larger))
  exact Nat.le_of_eq (by simp only [Nat.mul_pow,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm])

theorem max_power {a b : Nat} (ha : a^q ≤ C^q * n) (hb : b^q ≤ D^q * n) :
    (max a b)^q ≤ (max C D)^q * n := by
  by_cases le : a ≤ b
  · rw [Nat.max_eq_right le]
    exact Nat.le_trans hb (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_max_right _ _) _))
  rw [Nat.max_eq_left (Nat.le_of_not_ge le)]
  exact Nat.le_trans ha (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_max_left _ _) _))

def envelope (L R S : Nat → Nat) (n : Nat) :=
  max 1 (max (L n) (max (R n/n^2+1) (S n/(n^2*width n)+1)))

def bound (E C D : Nat) := max 1 (max E (max (max 1 (2*C)) (max 1 (2*D))))

theorem lift (h : At k R S C D) (hn : 0 < n) (hl : L n^(2*k) ≤ E^(2*k)*n) :
    envelope L R S n ^ (2*k) ≤ (bound E C D)^(2*k)*n := by
  exact max_power (Nat.le_mul_of_pos_right _ hn) (max_power hl (max_power
    (quotient hn (Nat.pow_pos hn) (rectangular (h.rect _ hn)))
    (quotient hn (Nat.mul_pos (Nat.pow_pos hn) (width_pos hn)) (square (h.square _ hn)))))

theorem fit_rect (L R S : Nat → Nat) (hn : 0 < n) : R n ≤ n^2 * envelope L R S n := by
  apply Nat.le_trans (fit (Nat.pow_pos hn))
  exact Nat.mul_le_mul_left _ (by unfold envelope; omega)

theorem fit_square (L R S : Nat → Nat) (hn : 0 < n) :
    S n ≤ n^2 * width n * envelope L R S n := by
  apply Nat.le_trans (fit (Nat.mul_pos (Nat.pow_pos hn) (width_pos hn)))
  exact Nat.mul_le_mul_left _ (by unfold envelope; omega)

/-- c can absorb the initial and final passes. The whole program may
depend on k. It cannot depend on m, n or on the entries of this input. -/
theorem separate (hk : 0 < k) (h : At k R S C D) (l : Subpoly L) (c : Nat) :
    ∃ A : Nat, 0 < A ∧ ∀ (m n t : Nat), 0 < n →
      t ≤ c*m*L n*phase n (width n) (R n) (S n) →
      t^(2*k) ≤ (A*m)^(2*k)*n^(5*k+2) := by
  obtain ⟨E,_,rate⟩ := l (2*k) (by omega)
  have large : 0 < bound E C D := by unfold bound;omega
  refine ⟨4*(c+1)*2*(bound E C D)^2,Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (by decide)) (Nat.pow_pos large),?_⟩
  intro m n t hn bill
  apply at_precision (c:=c+1) hn (by unfold envelope;omega)
    (fit_rect L R S hn) (fit_square L R S hn) (lift h hn (rate n hn))
  exact Nat.le_trans bill (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_succ _)) (by unfold envelope;omega)))

theorem precision (hk : 0 < k) (h : At k R S C D) (c d : Nat) :
    ∃ A : Nat, 0 < A ∧ ∀ (m n t : Nat), 0 < n →
      t ≤ c*m*(n.log2+1)^d*phase n (width n) (R n) (S n) →
      t^(2*k) ≤ (A*m)^(2*k)*n^(5*k+2) := by
  simpa only [Nat.one_mul] using separate hk h (FiveBoundLogs.polylog 1 d) c

/-- The stronger shared-kernel premise also yields the original Rates
statement. This bridge is optional for precision-dependent programs. -/
theorem common (kernels : ∀ i, 0 < i → ∃ A B, At i R S A B) (l : Subpoly L) :
    Rates (envelope L R S) R S := by
  refine ⟨fun n _ => by unfold envelope; omega,?_,fun _ => fit_rect L R S,
    fun _ => fit_square L R S⟩
  intro i hi
  obtain ⟨A,B,h⟩ := kernels i hi
  obtain ⟨E,_,rate⟩ := l (2*i) (by omega)
  refine ⟨bound E A B,by unfold bound;omega,?_⟩
  intro n hn
  have z := lift h hn (rate _ hn)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm i 2]
  exact Nat.le_trans z (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _))

#print axioms rectangular
#print axioms square
#print axioms fit
#print axioms quotient
#print axioms max_power
#print axioms lift
#print axioms fit_rect
#print axioms fit_square
#print axioms separate
#print axioms precision
#print axioms common
end FiveBoundKernels
