import ParitySweep
import ParityCheck

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
# An equivalent acceptance test with a reusable sparse cut schedule
The remaining matrix identities in the specification may be checked with
batched products. No complexity bound for Lean's list implementation is claimed.
-/
namespace ParityFast
open Lean.Grind ParityLayout ParityRank ParityBridge ParityBud ParityTerminal ParityCheck ParitySweep
variable {V R F P J : Type} [Field F] [DecidableEq V]
variable [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [DecidableEq F] [DecidableEq J]

def fastAccept (A : R → V → F) (rs : List R) (G : Pairs V) (w : V × V → P)
    (B : Pairs V) (z : Data R V F P J) (order : List V) : Bool :=
  let X := ends B
  let Y := ends z.N
  let D := dr (z.cs.map z.t)
  let E := dc (z.cs.map z.t)
  let M := restrict z.M (X++D) (Y++E)
  decide (order.Perm (X++D) ∧ G.Perm (B++z.N) ∧ (X++Y++ends (z.cs.map z.t)).Nodup ∧
    X.length = rs.length ∧ X.Nodup ∧ E.Nodup ∧
    (∀ x ∈ X, ∀ y ∈ X, left A z.origInv rs x y = if x=y then (1:F) else 0) ∧
    (∀ x ∈ E, ∀ y ∈ E, left M z.dummyInv D x y = if x=y then (1:F) else 0) ∧
    (∀ x ∈ D, ∀ y ∈ Y, mv M E (fun d => z.K d y) x = M x y) ∧
    (∀ i ∈ rs, ∀ y ∈ Y, mv A X (fun x => sch M z.K E x y) i = A i y) ∧
    z.cs.Nodup ∧
    (∀ j ∈ z.cs, ∀ e ∈ B++z.N, z.s j e.1 = z.s j e.2) ∧
    (∀ j ∈ z.cs, ∀ k ∈ z.cs, (z.s j (z.t k).1 ≠ z.s j (z.t k).2 ↔ j = k)) ∧
    (∀ j ∈ z.cs, 0 ≤ z.q j) ∧
    (∀ e ∈ B, z.a e.1 + z.a e.2 = -(w e)) ∧
    (∀ e ∈ z.N, z.a e.1 + z.a e.2 = w e) ∧
    sweep z.s z.q z.cs (fun x y v =>
      decide (z.M x y ≠ 0 → v ≤ z.a x + z.a y)) order (Y++E) = true ∧
    (∀ j ∈ z.cs, z.a (z.t j).1 + z.a (z.t j).2 = z.q j))

omit [DecidableEq P] [DecidableEq J] in
theorem panel_iff (M : V → V → F) (s : J → V → Bool) (q : J → P) (cs : List J)
    (a : V → P) (order U W : List V) (h : order.Perm U) :
    sweep s q cs (fun x y v => decide (M x y ≠ 0 → v ≤ a x + a y)) order W = true ↔
    ∀ x ∈ U, ∀ y ∈ W, restrict M U W x y ≠ 0 → sep s q cs x y ≤ a x + a y := by
  rw [sweep_iff]
  simp only [decide_eq_true_eq]
  constructor
  · intro f x hx y hy
    rw [restrict,if_pos (And.intro hx hy)]
    exact f x (h.mem_iff.mpr hx) y hy
  · intro f x hx y hy
    have hu := h.mem_iff.mp hx
    have g := f x hu y hy
    rwa [restrict,if_pos (And.intro hu hy)] at g

theorem fast_iff (A : R → V → F) (rs : List R) (G : Pairs V) (w : V × V → P)
    (B : Pairs V) (z : Data R V F P J) (order : List V) :
    fastAccept A rs G w B z order = true ↔
      order.Perm (ends B ++ dr (z.cs.map z.t)) ∧ accept A rs G w B z = true := by
  unfold fastAccept accept
  dsimp only
  rw [decide_eq_true_eq,decide_eq_true_eq]
  apply and_congr_right
  intro h
  rw [panel_iff _ _ _ _ _ _ _ _ h]

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem fast_sound (A : R → V → F) (rs : List R) (G : Pairs V) (w : V × V → P)
    (B : Pairs V) (z : Data R V F P J) (order : List V)
    (ok : fastAccept A rs G w B z order = true) : Minimum A rs G w B :=
  sound A rs G w B z ((fast_iff A rs G w B z order).mp ok).2

#print axioms panel_iff
#print axioms fast_iff
#print axioms fast_sound
end ParityFast
