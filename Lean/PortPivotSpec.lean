import PortGateGoal

/-! Ordered, division-free local pivot selection; no assumptions on the characteristic. Every pair of independent rows is dominated by the greedy two-row choice. -/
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


variable {a b r s : Nat}

def X (u : Input F P) (j i : Nat) := matrix u i (2*j)
def Y (u : Input F P) (j i : Nat) := matrix u i (2*j+1)
def Live (u : Input F P) (j i : Nat) := X u j i ≠ 0 ∨ Y u j i ≠ 0
instance (u : Input F P) (j i : Nat) : Decidable (Live u j i) := by unfold Live; infer_instance

def wedge (u : Input F P) (j a b : Nat) := X u j a * Y u j b - Y u j a * X u j b

structure Top (u : Input F P) (j a : Nat) : Prop where
  row : a < u.m
  live : Live u j a
  max : ∀ i < u.m, Live u j i → i ≤ a

structure Minor (u : Input F P) (j a b : Nat) : Prop where
  line : j < count u
  row : a < u.m
  col : b < u.m
  nz : wedge u j a b ≠ 0

structure Offer (u : Input F P) (j a b : Nat) : Prop extends Minor u j a b where
  top : Top u j a
  max : ∀ i < u.m, wedge u j a i ≠ 0 → i ≤ b

omit [DecidableEq F] in
theorem liveL (h : wedge u j a b ≠ 0) : Live u j a := by
  unfold Live
  unfold wedge at h
  grind

omit [DecidableEq F] in
theorem liveR (h : wedge u j a b ≠ 0) : Live u j b := by
  unfold Live
  unfold wedge at h
  grind

omit [DecidableEq F] in
theorem diagonal (u : Input F P) (j a : Nat) : wedge u j a a = 0 := by
  unfold wedge; grind

omit [DecidableEq F] in
theorem Top.descend (t : Top u j a) (bi : b < u.m) (nz : wedge u j a b ≠ 0) : b < a := by
  have h := t.max _ bi (liveR nz)
  exact Nat.lt_of_le_of_ne h (fun eq => nz (eq ▸ diagonal u j a))

omit [DecidableEq F] in
theorem Offer.down (h : Offer u j a b) : b < a := h.top.descend h.col h.nz

omit [DecidableEq F] in
theorem plucker (l : Live u j a) (h : wedge u j r s ≠ 0) :
    wedge u j a r ≠ 0 ∨ wedge u j a s ≠ 0 := by
  by_cases hr : wedge u j a r = 0
  · by_cases hs : wedge u j a s = 0
    · exfalso
      apply h
      have hx : X u j a * wedge u j r s = X u j r * wedge u j a s - X u j s * wedge u j a r := by
        unfold wedge; grind
      have hy : Y u j a * wedge u j r s = Y u j r * wedge u j a s - Y u j s * wedge u j a r := by
        unfold wedge; grind
      rw [hr,hs] at hx hy
      rcases l with n|n
      · have := Field.mul_inv_cancel n
        grind
      · have := Field.mul_inv_cancel n
        grind
    · exact .inr hs
  · exact .inl hr

omit [DecidableEq F] in
theorem Offer.dominates (o : Offer u j a b) (h : Minor u j r s) :
    (r ≤ b ∧ s ≤ a) ∨ (s ≤ b ∧ r ≤ a) := by
  rcases plucker o.top.live h.nz with h'|h'
  · exact .inl ⟨o.max _ h.row h',o.top.max _ h.col (liveR h.nz)⟩
  · exact .inr ⟨o.max _ h.col h',o.top.max _ h.row (liveL h.nz)⟩

omit [DecidableEq F] in
theorem Offer.unique (o : Offer u j a b) (o' : Offer u j r s) : a=r ∧ b=s := by
  have l := o.top.max _ o'.row o'.top.live
  have k := o'.top.max _ o.row o.top.live
  have e : a=r := by omega
  subst r
  exact ⟨rfl,Nat.le_antisymm (o'.max _ o.col o.nz) (o.max _ o'.col o'.nz)⟩

omit [DecidableEq F] in
theorem penaltyOffer (u : Input F P) (hj : j < count u) (pad : u.g ≤ j) :
    Offer u j (2*(j-u.g)+1) (2*(j-u.g)) := by
  have L : 2*(j-u.g)+1 < u.m := by unfold count at hj; omega
  have R : 2*(j-u.g) < u.m := by omega
  have xx (i : Nat) (hi : i < u.m) :
      X u j i = if i=2*(j-u.g) then 1 else 0 := by
    unfold X matrix Input.n
    rw [if_pos hi,if_neg (by omega)]
    split <;> split <;> first | rfl | omega
  have yy (i : Nat) (hi : i < u.m) :
      Y u j i = if i=2*(j-u.g)+1 then 1 else 0 := by
    unfold Y matrix Input.n
    rw [if_pos hi,if_neg (by omega)]
    split <;> split <;> first | rfl | omega
  have nz : wedge u j (2*(j-u.g)+1) (2*(j-u.g)) ≠ 0 := by
    rw [wedge,xx _ L,yy _ L,xx _ R,yy _ R,if_pos rfl,if_pos rfl,if_neg (by omega),if_neg (by omega)]
    have ho : (0:F) ≠ 1 := Field.zero_ne_one
    grind
  refine ⟨⟨hj,L,R,nz⟩,⟨L,liveL nz,?_⟩,?_⟩
  · intro i hi hl
    rw [Live,xx _ hi,yy _ hi] at hl
    split at hl <;> split at hl <;> grind
  · intro i hi hi'
    rw [wedge,xx _ L,xx _ hi,if_neg (by omega)] at hi'
    split at hi' <;> grind

end PortPivot

