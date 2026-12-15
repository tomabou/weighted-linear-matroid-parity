import WordRAM
import Mathlib.Tactic.Ring

/-! A fixed (field-, degree- and program-dependent) coefficient in the
logarithmic word size suffices for any certified polynomial bound on the
actual price and address domains. No result is assumed for the bound itself. -/
namespace WordRAM
def logUnit (n : Nat) := (n+2).log2+1
def logWords (K D n : Nat) := ((K+1).log2+1)+(D+1)*logUnit n

theorem logWords_width (K D n : Nat) :
    logUnit n ≤ logWords K D n ∧ logWords K D n ≤ ((K+1).log2+D+2)*logUnit n := by
  have h1 : 1≤logUnit n := by unfold logUnit; omega
  have h2 : logUnit n≤(D+1)*logUnit n := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (logUnit n) (by omega : 1≤D+1)
  have h3 := Nat.mul_le_mul_left ((K+1).log2+1) h1
  rw [Nat.mul_one] at h3
  refine ⟨Nat.le_trans h2 (Nat.le_add_left _ _),?_⟩
  unfold logWords
  have e : ((K+1).log2+D+2)*logUnit n =
      ((K+1).log2+1)*logUnit n+(D+1)*logUnit n := by
    rw [←Nat.add_mul]
    congr 1
    omega
  rw [e]
  exact Nat.add_le_add_right h3 _

theorem logWords_room (K D n B : Nat) (bound : B≤K*(n+2)^D) :
    Small (logWords K D n) B := by
  have top : K+1<2^((K+1).log2+1) :=
    (Nat.log2_lt (by omega)).mp (by omega)
  have nTop : n+2<2^logUnit n :=
    (Nat.log2_lt (by omega)).mp (by unfold logUnit; omega)
  have pow : (n+2)^D≤(2^logUnit n)^(D+1) := by
    exact Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_lt nTop) _)
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega))
  unfold Small logWords
  rw [Nat.pow_add,Nat.mul_comm (D+1),Nat.pow_mul]
  have mid : K*(n+2)^D < 2^((K+1).log2+1)*(n+2)^D :=
    Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
  exact Nat.lt_of_le_of_lt bound (Nat.lt_of_lt_of_le mid (Nat.mul_le_mul_left _ pow))

theorem logWords_int {K D n : Nat} {z : Int} (bound : z.natAbs≤K*(n+2)^D) :
    Fits (logWords K D n) z := logWords_room _ _ _ _ bound

#print axioms logWords_room
#print axioms logWords_width
end WordRAM
