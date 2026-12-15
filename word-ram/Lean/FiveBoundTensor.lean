import FiveBoundKernels

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Block recursion for the two multiplication kernels. This file derives the
price hypotheses at arbitrary n from one fixed block size and rank bound
per kernel. It does not construct a bilinear decomposition or prove that a
particular matrix program realizes the recurrence.
-/
namespace FiveBoundTensor
open FiveBound FiveBoundKernels

/-- Minimal recursion depth for zero padding. -/
def depth (d : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let h := depth d n
    if n+1 ≤ d^h then h else h+1

variable {d s n q r e c : Nat}

theorem depth_iff (hd : 1 < d) {h : Nat} :
    depth d n ≤ h ↔ n ≤ d^h := by
  induction n generalizing h with
  | zero => simp [depth]
  | succ n ih =>
    have cover := (ih (h:=depth d n)).mp (Nat.le_refl _)
    have more : n+1 ≤ d^(depth d n+1) :=
      Nat.lt_of_le_of_lt cover (Nat.pow_lt_pow_right hd (Nat.lt_succ_self _))
    have hd' : 0 < d := by omega
    rw [depth]
    split
    next le =>
      exact ⟨fun a => Nat.le_trans le (Nat.pow_le_pow_right hd' a),
        fun a => (ih (h:=h)).mpr (by omega)⟩
    next bad =>
      refine ⟨fun a => Nat.le_trans more (Nat.pow_le_pow_right hd' a),?_⟩
      intro le
      exact Nat.lt_of_not_ge (fun small =>
        bad (Nat.le_trans le (Nat.pow_le_pow_right hd' small)))

theorem padding (hd : 1 < d) (hn : 0 < n) :
    n ≤ d^(depth d n) ∧ d^(depth d n) ≤ d*n := by
  refine ⟨(depth_iff hd).mp (Nat.le_refl _),?_⟩
  cases eq : depth d n with
  | zero => exact Nat.mul_pos (by omega) hn
  | succ h =>
    have small : d^h < n := Nat.lt_of_not_ge (fun bad => by
      have := (depth_iff hd).mpr bad
      omega)
    rw [Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt small)

theorem rectangular_padding (hs : 1 < s^2) (hn : 0 < n) :
    let h := depth (s^2) n
    n ≤ (s^2)^h ∧ width n ≤ s^h ∧ (s^2)^h ≤ s^2*n := by
  intro h
  obtain ⟨a,b⟩ := padding hs hn
  refine ⟨a,width_iff.mpr ?_,b⟩
  rw [←Nat.pow_mul,Nat.mul_comm h 2,Nat.pow_mul]
  exact a

/-- r recursive multiplications and c times the square of the padded
side for the pre/post linear combinations. c also pays the scalar leaf. -/
def charge (d r c : Nat) : Nat → Nat
  | 0 => c
  | h+1 => r * charge d r c h + c * (d^(h+1))^2

def cost (d r c n : Nat) := charge d r c (depth d n)

theorem counted {T : Nat → Nat} (init : T 0 ≤ c)
    (step : ∀ h, T (h+1) ≤ r*T h + c*(d^(h+1))^2) (h : Nat) :
    T h ≤ charge d r c h := by
  induction h with
  | zero => exact init
  | succ h ih =>
    rw [charge]
    exact Nat.le_trans (step h) (Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) _)

/-- r can equal d². A slightly larger integer majorant absorbs the linear
part of the recurrence, even in that case. -/
def major (d r : Nat) := max r (d^2+1)
def reserve (d c : Nat) := c*d^2

theorem recursion (d r c h : Nat) :
    charge d r c h + reserve d c * (d^2)^h ≤
      (major d r)^h * (c+reserve d c) := by
  induction h with
  | zero => simp [charge]
  | succ h ih =>
    let b := d^2
    let w := reserve d c
    let a := major d r
    have id : c*(d^(h+1))^2 + w*b^(h+1) = (b+1)*(w*b^h) := by
      rw [←Nat.pow_mul,Nat.mul_comm (h+1) 2,Nat.pow_mul]
      change c*b^(h+1) + w*b^(h+1) = _
      rw [Nat.pow_succ,Nat.succ_mul]
      change c*(b^h*b) + (c*b)*(b^h*b) = b*(c*b*b^h) + c*b*b^h
      exact (Nat.add_comm _ _).trans (by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm])
    rw [charge,Nat.add_assoc,id,Nat.pow_succ,Nat.mul_comm _ (major d r),Nat.mul_assoc]
    apply Nat.le_trans _ (Nat.mul_le_mul_left a ih)
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
      (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))

theorem rank (hd : 1 < d) (large : 2^q ≤ d)
    (room : 2*q+1 ≤ e) (hr : r^q ≤ d^e) : (major d r)^q ≤ d^e := by
  unfold major
  by_cases high : d^2+1 ≤ r
  · rwa [Nat.max_eq_left high]
  rw [Nat.max_eq_right (Nat.le_of_not_ge high)]
  have hb : 1 ≤ d^2 := Nat.pow_pos (by omega)
  apply Nat.le_trans (Nat.pow_le_pow_left (show d^2+1 ≤ 2*d^2 by omega) q)
  rw [Nat.mul_pow,←Nat.pow_mul]
  apply Nat.le_trans (Nat.mul_le_mul_right _ large)
  rw [Nat.mul_comm,←Nat.pow_succ]
  exact Nat.pow_le_pow_right (by omega) room

def coeff (d c e : Nat) := d^e*(c+reserve d c)

theorem estimate {T A : Nat} (hq : 0 < q) (hd : 1 < d) (large : 2^q ≤ d)
    (room : 2*q+1 ≤ e) (hr : r^q ≤ d^e) (hn : 0 < n)
    (bound : T ≤ (major d r)^(depth d n)*A) :
    T^q ≤ (d^e*A)^q*n^e := by
  let h := depth d n
  have high := (padding hd hn).2
  have eq : (major d r ^ h)^q ≤ d^e * n^e := by
    rw [←Nat.pow_mul,Nat.mul_comm h q,Nat.pow_mul]
    apply Nat.le_trans (Nat.pow_le_pow_left (rank hd large room hr) h)
    rw [←Nat.pow_mul,Nat.mul_comm e h,Nat.pow_mul,←Nat.mul_pow]
    exact Nat.pow_le_pow_left high _
  apply Nat.le_trans (Nat.pow_le_pow_left bound q)
  rw [Nat.mul_pow,Nat.mul_pow (d^e)]
  apply Nat.le_trans (Nat.mul_le_mul_right _ eq)
  apply Nat.le_trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right (n^e) (Nat.le_self_pow (Nat.ne_of_gt hq) (d^e))))
  exact Nat.le_of_eq (by simp only [Nat.mul_comm,Nat.mul_left_comm])

theorem kernel (hq : 0 < q) (hd : 1 < d) (large : 2^q ≤ d)
    (room : 2*q+1 ≤ e) (hr : r^q ≤ d^e) (hn : 0 < n) :
    (cost d r c n)^q ≤ (coeff d c e)^q * n^e := by
  exact estimate hq hd large room hr hn
    (Nat.le_trans (Nat.le_add_right _ _) (recursion d r c (depth d n)))

/-- Rounding, the full recursion and the additive term c*N² are paid.
The two decompositions are allowed to change with k. -/
theorem kernels {k t b : Nat} (hk : 0 < k) (hs : 1 < s^2) (hd : 1 < d)
    (rs : 2^(2*k) ≤ s^2) (sd : 2^(4*k) ≤ d)
    (rect : r^(2*k) ≤ (s^2)^(4*k+1)) (square : t^(4*k) ≤ d^(9*k+2)) :
    At k (cost (s^2) r c) (cost d t b)
      (coeff (s^2) c (4*k+1)) (coeff d b (9*k+2)) := by
  exact ⟨fun n hn => kernel (by omega) hs rs (by omega) rect hn,
    fun n hn => kernel (by omega) hd sd (by omega) square hn⟩

#print axioms depth_iff
#print axioms padding
#print axioms rectangular_padding
#print axioms counted
#print axioms recursion
#print axioms rank
#print axioms estimate
#print axioms kernel
#print axioms kernels
end FiveBoundTensor
