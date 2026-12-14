import PortCountDrop

/-! Finite termination of the forward branch across *arbitrarily many*
positive clocks. The estimate here is quadratic in width; it is NOT
the linear event count required by the final complexity theorem. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice
open ForestLine.Executable

namespace Potential
variable {F P : Type} {s z : Frontline F P}

def envelope (s : Frontline F P) := s.width+2*rank s.desk s.mark

theorem total (s : Frontline F P) : envelope s≤7*s.width := by
  have h : rank s.desk s.mark ≤ 3*s.width := rankBound _ _
  unfold envelope;omega

variable [Field F] [IntModule P] [LE P]

noncomputable def energy (s : Frontline F P) :=
  rank s.desk s.mark*(envelope s+1)+(risk s.desk).length

theorem energyBound (s : Frontline F P) : energy s<(3*s.width+1)*(7*s.width+1) := by
  have le : rank s.desk s.mark ≤ 3*s.width := rankBound _ _
  have end1 : rank s.desk s.mark*(envelope s+1)≤3*s.width*(7*s.width+1) := Nat.mul_le_mul le (Nat.succ_le_succ (total s))
  have r : (risk s.desk).length≤s.width := riskBound _
  rw [Nat.succ_mul]
  unfold energy
  omega

theorem less (q : Down s z) (grow : z.width ≤ s.width+2) :
    envelope z ≤ envelope s ∧ energy z < energy s := by
  obtain r|⟨eq,same,sm⟩ := q
  · have shorter : envelope z ≤ envelope s := by unfold envelope;omega
    have eq : (rank z.desk z.mark+1)*(envelope z+1)≤rank s.desk s.mark*(envelope s+1) := Nat.mul_le_mul (Nat.succ_le_of_lt r) (Nat.succ_le_succ shorter)
    have low : (risk z.desk).length≤z.width := riskBound _
    have margin : z.width≤envelope z := Nat.le_add_right _ _
    rw [Nat.succ_mul] at eq
    unfold energy
    omega
  have eqM : envelope z=envelope s := by rw [envelope,envelope,same,eq]
  rw [energy,energy,eqM,eq]
  omega

#print axioms total
#print axioms energyBound
#print axioms less

end Potential
open Potential
variable {F P : Type} [Field F] [IntModule P] [LE P] [DecidableEq F] [DecidableEq P]
  [DecidableLE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {s z : Frontline F P} {u : Input F P} {sc : Scalars P}
  {w w' : Books P} {n : Nat}

namespace Counts

theorem spent (q : Counts sc u s w z w' n) (f : Forward s.desk s.mark) :
    envelope z≤envelope s ∧ n+energy z≤energy s := by
  induction q with
  | zero a e =>
    obtain ⟨size,dec⟩ := less (drop a f e) (a.armed.ready.step e).2.2
    exact ⟨size,by omega⟩
  | @move s w δ a _ _ pos =>
    have no : rank (s.shift δ).desk (s.shift δ).mark=rank s.desk s.mark := rfl
    have width : envelope (s.shift δ)=envelope s := rfl
    have small : (risk (s.shift δ).desk).length ≤ (risk s.desk).length :=
      ticking a.armed.ready.live pos
    rw [energy,energy,width,no]
    omega
  | refl => simp
  | trans l r il ir =>
    obtain ⟨b,c⟩ := il f
    obtain ⟨d,e⟩ := ir (l.journey.forward f)
    exact ⟨Nat.le_trans d b,by omega⟩

theorem sharp (q : Counts sc u s w z w' n) (f : Forward s.desk s.mark) :
    n < (3*s.width+1)*(7*s.width+1) := by
  have := (q.spent f).2
  have := energyBound s
  omega

theorem bound (q : Counts sc u s w z w' n) (f : Forward s.desk s.mark) :
    n ≤ (5*s.width+1)*(11*s.width+1) :=
  Nat.le_trans (Nat.le_of_lt (q.sharp f)) (Nat.mul_le_mul (by omega) (by omega))

theorem widthBound (q : Counts sc u s w z w' n) (f : Forward s.desk s.mark) :
    z.width ≤ 7*s.width :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (q.spent f).1 (total s))

#print axioms spent
#print axioms sharp
#print axioms bound
#print axioms widthBound

end Counts
end PortChart.Exit
