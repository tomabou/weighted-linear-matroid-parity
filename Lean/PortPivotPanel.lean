import PortPivotShear

/-! The sheared panel has one incoming gate, and its other endpoint is dark on the sending row. A rank-one pair has no other live endpoint at all. -/
set_option linter.deprecated false

namespace PortPivot
open PortEvent
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F]
variable {u : Input F P} {x y z : Ctrl F P} {i j : Nat}


variable {a b : Nat}

def lead (u : Input F P) (j : Nat) := if X u j (gate u j) = 0 then 2*j+1 else 2*j
def trail (u : Input F P) (j : Nat) := if X u j (gate u j) = 0 then 2*j else 2*j+1

def V (u : Input F P) (j i : Nat) := normalized u i (lead u j)
def W (u : Input F P) (j i : Nat) := normalized u i (trail u j)

theorem order (u : Input F P) (j : Nat) :
    (lead u j = 2*j ∧ trail u j = 2*j+1) ∨
    (lead u j = 2*j+1 ∧ trail u j = 2*j) := by
  unfold lead trail
  split <;> simp

theorem order_ne (u : Input F P) (j : Nat) : lead u j ≠ trail u j := by
  have := order u j; omega

theorem idx_le (u : Input F P) (j : Nat) : lead u j / 2 = j ∧ trail u j / 2 = j := by
  have := order u j; omega

theorem norm_even (even : u.m%2=0) (hj : j < count u) (i : Nat) :
    normalized u i (2*j) = X u j i := by
  have := bounds even
  rw [normalized,shear_even,augmented,if_pos (by omega)]; rfl

theorem norm_odd (even : u.m%2=0) (hj : j < count u) (i : Nat) :
    normalized u i (2*j+1) = Y u j i - amount u j * X u j i := by
  have := bounds even
  rw [normalized,shear_odd,augmented,if_pos (by omega),augmented,if_pos (by omega)]; rfl

theorem norm_root (even : u.m%2=0) (i a : Nat) :
    normalized u i (root u a) = if a=i then 1 else 0 := by
  rw [normalized,launchIndex u even,shear_even,augmented,if_neg (by have := bounds even;omega),
    launchIndex u even]
  split <;> split <;> first | rfl | omega

theorem norm_passive (even : u.m%2=0) (i a : Nat) :
    normalized u i (root u a+1) = 0 := by
  rw [normalized,launchIndex u even,shear_odd,←launchIndex u even,passive,amount,if_neg (by omega)]
  grind

theorem lead_entry (even : u.m%2=0) (hj : j < count u) (i : Nat) :
    V u j i = if X u j (gate u j) = 0 then Y u j i else X u j i := by
  unfold V lead
  split
  · rw [norm_odd even hj,amount,if_neg (by grind)]
    grind
  · exact norm_even even hj i

theorem lead_live (even : u.m%2=0) (hj : j < count u) (nz : V u j i ≠ 0) :
    Live u j i := by
  rw [lead_entry even hj] at nz
  unfold Live
  split at nz <;> grind

theorem lead_top (even : u.m%2=0) (hj : j < count u) (t : Top u j a) :
    V u j a ≠ 0 := by
  have l := t.live
  rw [lead_entry even hj,gate_of_top t]
  unfold Live at l
  split <;> grind

theorem trail_entry (even : u.m%2=0) (hj : j < count u) (hi : i < u.m) :
    W u j i ≠ 0 ↔ wedge u j (gate u j) i ≠ 0 := by
  unfold W trail
  split
  · rename_i z
    rw [norm_even even hj,wedge,z]
    constructor
    · intro nx
      have l := (gate_exists (.inl nx : Live u j i) hi).live
      unfold Live at l
      have ny : Y u j (gate u j) ≠ 0 := by grind
      have := Field.mul_inv_cancel ny
      grind
    · grind
  · rename_i nz
    rw [norm_odd even hj,wedge,amount,if_pos ⟨hj,nz⟩,Field.div_eq_mul_inv]
    have := Field.mul_inv_cancel nz
    grind

theorem same_sender (even : u.m%2=0) (hj : j < count u) (t : Top u j a) :
    W u j a = 0 := by
  apply Classical.byContradiction
  intro n
  have h := (trail_entry even hj t.row).mp n
  rw [gate_of_top t] at h
  exact h (diagonal u j a)

theorem rank_one_dark (even : u.m%2=0) (hj : j < count u) (t : Top u j a)
    (h : follower u j a = none) (hi : i < u.m) :
    W u j i = 0 := by
  apply Classical.byContradiction
  intro n
  have z := (trail_entry even hj hi).mp n
  rw [gate_of_top t] at z
  exact z (rank_one t h i hi)

theorem Offer.trail_live (o : Offer u j a b) (even : u.m%2=0) : W u j b ≠ 0 := by
  rw [trail_entry even o.line o.col,gate_of_top o.top]
  exact o.nz

theorem trail_minor (even : u.m%2=0) (hj : j < count u) (hi : i < u.m)
    (nz : W u j i ≠ 0) : Minor u j (gate u j) i := by
  have h := (trail_entry even hj hi).mp nz
  exact ⟨hj,(gate_exists (liveR h) hi).row,hi,h⟩

end PortPivot

