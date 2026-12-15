import WordBootTime

/-! Fold local power-style charges into the same exponent for a complete
native journal. The obligations are bounds on measured cost values. -/
namespace WordRAM.WordTime

def maxFee (xs : List Nat) : Nat := xs.foldr max 0

theorem maxFee_pow {r B : Nat} (xs : List Nat) (h : ∀ q∈xs,q^r≤B)
    (hr : 0<r) : (maxFee xs)^r≤B := by
  induction xs with
  | nil => simp [maxFee,Nat.zero_pow hr]
  | cons a xs ih =>
    have aa := h a (by simp)
    have bb := ih (fun y hy=>h y (by simp [hy]))
    change (max a (maxFee xs))^r≤B
    rcases Nat.le_total a (maxFee xs) with e|e
    · rwa [Nat.max_eq_right e]
    · rwa [Nat.max_eq_left e]

theorem fees_le (xs : List Nat) : xs.sum ≤ xs.length*maxFee xs := by
  induction xs with
  | nil => simp [maxFee]
  | cons a xs ih =>
    change a+xs.sum ≤ (xs.length+1)*max a (maxFee xs)
    have qa := Nat.le_max_left a (maxFee xs)
    have qb := Nat.mul_le_mul_left xs.length (Nat.le_max_right a (maxFee xs))
    rw [Nat.add_mul,Nat.one_mul]
    omega

theorem fees_power {k m n C : Nat} (hk : 0<k) (xs : List Nat) (length : xs.length≤m)
    (h : ∀ q∈xs,q^(2*k)≤C^(2*k)*n^(5*k+1)) :
    xs.sum^(2*k)≤(C*m)^(2*k)*n^(5*k+1) := by
  have up := maxFee_pow xs h (by omega)
  have x := fees_le xs
  calc
    xs.sum^(2*k) ≤ (xs.length*maxFee xs)^(2*k) := Nat.pow_le_pow_left x _
    _ = xs.length^(2*k)*(maxFee xs)^(2*k) := Nat.mul_pow _ _ _
    _ ≤ m^(2*k)*(C^(2*k)*n^(5*k+1)) := Nat.mul_le_mul (Nat.pow_le_pow_left length _) up
    _ = (C*m)^(2*k)*n^(5*k+1) := by simp only [Nat.mul_pow]; ring

theorem union_power {k n m C D p q : Nat}
    (h : p^(2*k)≤(C*m)^(2*k)*n^(5*k+1))
    (f : q^(2*k)≤(D*m)^(2*k)*n^(5*k+1)) :
    (p+q)^(2*k)≤((2*max C D)*m)^(2*k)*n^(5*k+1) := by
  have pq : p+q≤2*max p q := by
    have a := Nat.le_max_left p q
    have b := Nat.le_max_right p q
    omega
  have a : (max p q)^(2*k)≤((max C D)*m)^(2*k)*n^(5*k+1) := by
    rcases Nat.le_total p q with r|r
    · rw [Nat.max_eq_right r]
      exact Nat.le_trans f (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
        (Nat.mul_le_mul_right m (Nat.le_max_right C D)) _))
    · rw [Nat.max_eq_left r]
      exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
        (Nat.mul_le_mul_right m (Nat.le_max_left C D)) _))
  calc
    (p+q)^(2*k) ≤ (2*max p q)^(2*k) := Nat.pow_le_pow_left pq _
    _ = 2^(2*k)*(max p q)^(2*k) := Nat.mul_pow _ _ _
    _ ≤ 2^(2*k)*(((max C D)*m)^(2*k)*n^(5*k+1)) := Nat.mul_le_mul_left _ a
    _ = ((2*max C D)*m)^(2*k)*n^(5*k+1) := by simp only [Nat.mul_pow]; ring

#print axioms fees_power
#print axioms union_power
end WordRAM.WordTime
