import TensorSeedCast

/-!
Cost of a fixed whole-level controller, including logarithmically many
passes. Block dimensions are chosen once, never as a function of n.
-/
namespace TensorLoopPrice
open TensorBlocks TensorAVZ TensorCertificate TensorSeedCast FiveBoundTensor

variable {q e r d C j B n : Nat} {sh : Shape} {t : Table}

theorem doubling (hq : 0 < q) (room : 2*q+1 ≤ e)
    (hd : 1 < d) (enough : 2^(2*q)*max 1 C ≤ d)
    (low : r^(q*2) ≤ C*d^(2*e-1)) :
    (2*max r (d*d))^q ≤ d^e := by
  have small : (d*d)^(q*2) ≤ d^(2*e-1) := by
    rw [←Nat.pow_two,←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have lim : (max r (d*d))^(q*2) ≤ max 1 C*d^(2*e-1) := by
    by_cases h : d*d ≤ r
    · rw [Nat.max_eq_left h]
      exact Nat.le_trans low (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
    rw [Nat.max_eq_right (Nat.le_of_not_ge h)]
    exact Nat.le_trans small (Nat.le_mul_of_pos_left _ (by omega))
  have enlarged : (2*max r (d*d))^(q*2) ≤ (2^(2*q)*max 1 C)*d^(2*e-1) := by
    rw [Nat.mul_pow,Nat.mul_comm 2 q,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ lim
  have enough' := Nat.le_trans enlarged (Nat.mul_le_mul_right _ enough)
  rw [Nat.pow_mul,←Nat.pow_succ',show (2*e-1).succ=2*e by omega,Nat.mul_comm 2 e,
    Nat.pow_mul] at enough'
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp enough'

theorem pick (h : Exact sh q e) (hq : 0 < q) (room : 2*q+1 ≤ e) :
    ∃ t : Table, t.d=side sh t.b ∧ t.L=1 ∧ Certificate t 0 ∧
      (2*max t.r (t.d*t.d))^q ≤ t.d^e := by
  obtain ⟨C,get⟩ := h
  obtain ⟨u,shape,big,⟨unit,cert⟩,rank⟩ := get (2^(2*q)*max 1 C)
  exact ⟨u,shape,unit,cert,doubling hq room u.wide big rank⟩

/-- Alternative input using the twice-precise rectangular branch. -/
theorem precise {w : Nat → Nat} {p : Nat} (b : TensorUniform.Branch (2*q) (2*e-1) w p)
    (hq : 0 < q) (room : 2*q+1 ≤ e) :
    (2*max b.tab.r (b.tab.d*b.tab.d))^q ≤ b.tab.d^e := by
  apply doubling (C:=1) hq room b.tab.wide
  · simpa using b.size
  rw [Nat.one_mul,Nat.mul_comm q]
  exact b.rank

def period (t : Table) (B N : Nat) :=
  B*(depth t.d N+1)*max t.r (t.d*t.d)^depth t.d N

theorem atDepth {h : Nat} (rank : (2*max r (d*d))^q ≤ d^e)
    (time : j ≤ B*(h+1)*max r (d*d)^h) :
    j^q ≤ B^q*(d^h)^e := by
  have first : j ≤ B*(2*max r (d*d))^h := by
    rw [Nat.mul_pow,←Nat.mul_assoc]
    exact Nat.le_trans time (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (show h+1 ≤ 2^h from Nat.lt_two_pow_self)))
  apply Nat.le_trans (Nat.pow_le_pow_left first _)
  rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm h q,Nat.pow_mul]
  apply Nat.mul_le_mul_left
  rw [←Nat.pow_mul d,Nat.mul_comm h e,Nat.pow_mul d]
  exact Nat.pow_le_pow_left rank _

theorem scale (_hq : 0 < q) (he : e ≤ 3*q) (hn : 0 < n) {D : Nat} (hD : 0 < D)
    (rank : (2*max t.r (t.d*t.d))^q ≤ t.d^e)
    (time : j ≤ period t B (D*n)) :
    j^q ≤ (B*(D*t.d)^3)^q*n^e := by
  have h := atDepth (h:=depth t.d (D*n)) rank time
  have pad := (padding t.wide (Nat.mul_pos hD hn)).2
  rw [←Nat.mul_assoc,Nat.mul_comm t.d D] at pad
  apply Nat.le_trans (Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left pad _)))
  rw [Nat.mul_pow (D*t.d) n,Nat.mul_pow B,←Nat.pow_mul,←Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_right (Nat.mul_pos hD (by have := t.wide;omega)) he

theorem bound (hq : 0 < q) (e3 : e ≤ 3*q) (hn : 0 < n)
    (rank : (2*max t.r (t.d*t.d))^q ≤ t.d^e)
    (time : j ≤ B*(depth t.d (64*n)+1)*max t.r (t.d*t.d)^depth t.d (64*n)) :
    j^q ≤ (B*(64*t.d)^3)^q*n^e :=
  scale hq e3 hn (by decide : 0 < 64) rank time

#print axioms doubling
#print axioms pick
#print axioms precise
#print axioms atDepth
#print axioms scale
#print axioms bound
end TensorLoopPrice
