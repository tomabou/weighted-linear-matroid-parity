import PortResidual

/-!
Charge the actual first chart as O(m n^2), not O(n^2). The rest of
the phases consume their own individual transcript envelope. The last
output pass also fits, even for m=2. All constants are independent of
the input, weights, and field. The exact power bound matches FiveMachine.
-/
namespace PortWeightedCost
open PortBill PortDispatchLedger PortDispatchSteps PortResidual
open RollKernel (Recipe)
open FiveBound (width phase)

variable {k m n g c deg C i j : Nat} {a : Recipe .rect (2*k) (4*k+1)}

def base (a : Recipe .rect (2*k) (4*k+1)) (deg n : Nat) :=
  (n.log2+1)^deg * phase n (width n) (kernel a n) 0

def scale (a : Recipe .rect (2*k) (4*k+1)) (C c : Nat) :=
  4096*(C+3220)+2000000*total a c+12

theorem floor (a : Recipe .rect (2*k) (4*k+1)) (c deg : Nat) (hn : 0<n) :
    10260*n^2 ≤ period a c deg n := by
  unfold period tariff
  rw [PortFuel.scale]
  have lo : 10260≤total a c := by
    have q := (PortGraftLedger.covers a).2.2
    unfold total minimum
    omega
  apply Nat.mul_le_mul (Nat.le_trans lo (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))))
  have sq : n^2≤60*(physical n)^2 := by
    have h : n≤physical n := by unfold physical;omega
    exact Nat.le_trans (Nat.pow_le_pow_left h _)
      (Nat.le_mul_of_pos_left _ (by decide))
  have p := Nat.le_trans sq (Nat.le_mul_of_pos_right _ (FiveBound.width_pos hn))
  simp only [cost,ceiling,rent,PhaseMachine.Bill.price]
  omega

theorem square (a : Recipe .rect (2*k) (4*k+1)) (deg : Nat) (hn : 0<n) :
    n^2 ≤ base a deg n := by
  apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _)))
  have h := Nat.le_mul_of_pos_right (n^2) (FiveBound.width_pos hn)
  unfold phase
  omega

theorem phaseCost (a : Recipe .rect (2*k) (4*k+1)) (c deg : Nat) (hn : 0<n) :
    period a c deg n ≤ (2000000*total a c)*base a deg n := by
  unfold period tariff
  rw [PortFuel.scale]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (PortBill.price_limit hn (kernel a n)))
  unfold PortAdaptive.factor base
  exact Nat.le_of_eq (by ac_rfl)

theorem header (a : Recipe .rect (2*k) (4*k+1)) (deg C m : Nat) (hn : 0<n) :
    (C+3220)*(m*(64*n)*(64*n)) ≤ 4096*(C+3220)*(m*base a deg n) := by
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left m (square a deg hn)))
  rw [Nat.pow_two,show (4096:Nat)=64*64 by decide]
  exact Nat.le_of_eq (by ac_rfl)

theorem charged (hm : 0<m) (hmn : m≤n) (hg : g≤n)
    (initial : i ≤ (C+3220)*(m*(64*n)*(64*n)))
    (tail : j ≤ m*period a c deg n+3*(m/2)+5*g+3) :
    j+i ≤ scale a C c*m*(n.log2+1)^deg*phase n (width n) (kernel a n) 0 := by
  have hn := Nat.lt_of_lt_of_le hm hmn
  have hp := Nat.le_trans initial (header a deg C m hn)
  have hq := Nat.mul_le_mul_left m (phaseCost a c deg hn)
  rw [Nat.mul_left_comm m] at hq
  have lin : n≤m*base a deg n :=
    Nat.le_trans (Nat.le_self_pow (by decide : 2≠0) n)
      (Nat.le_trans (square a deg hn) (Nat.le_mul_of_pos_left _ hm))
  rw [Nat.mul_assoc]
  change j+i ≤ scale a C c*m*base a deg n
  rw [Nat.mul_assoc,scale,Nat.add_mul,Nat.add_mul]
  omega

theorem exponent (a : Recipe .rect (2*k) (4*k+1)) (hk : 0<k) (C c deg : Nat) :
    ∃ A, 0<A ∧ ∀ (m n g i j : Nat), 0<m → m≤n → g≤n →
      i ≤ (C+3220)*(m*(64*n)*(64*n)) →
      j ≤ m*period a c deg n+3*(m/2)+5*g+3 →
      (j+i)^(2*k) ≤ (A*m)^(2*k)*n^(5*k+2) := by
  have rates : FiveBoundKernels.At k (kernel a) (fun _ => 0) (StencilRepeat.coeff a 64) 0 := by
    constructor
    · exact fun _ hn => PortDispatchLedger.rate a hn
    · intro n _
      simp [Nat.zero_pow (show 0<4*k by omega)]
  obtain ⟨A,pos,time⟩ := FiveBoundKernels.precision hk rates (scale a C c) deg
  exact ⟨A,pos,fun _ _ _ _ _ hm hmn hg init tail =>
    time _ _ _ (Nat.lt_of_lt_of_le hm hmn) (charged hm hmn hg init tail)⟩

#print axioms floor
#print axioms charged
#print axioms exponent
end PortWeightedCost
