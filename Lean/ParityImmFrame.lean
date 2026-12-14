import ParityImmUnits
import ParityImmReady
import ParityImmDual

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Post-contraction frame with its literal (external) row list, effective
heights, and a single new unit containing both dummy names.
-/
namespace ImmFrame
open Lean.Grind ParityCode ParityGuard ParityGrowthSolve ParityPricePlain
  ParityPriceMotion ParityPriceDigits ParityCollision ParityBud ImmReady
  ParityShieldPort

variable {F P : Type} (u : Input F P) [IntModule P] [Field F] [DecidableEq F]
  (t : ParityInit.Table Nat F) (z : Result P) (g a : Nat) (B' : List Nat)

def frame : Frame Nat Nat (ParityPrice.Lex P) where
  block i := if i = T u ∨ i = D u then g/2 else i/2
  role i := if i = D u then .minus else (ParityGrowth.frame u t.B z.h z.forest).role i
  pos i := decide (i ∈ B')
  h := ParityProgressWitness.height (ImmDual.sets S (T u) g a)
    (g/2::cuts u t) (ImmDual.height (physical u t z.h z.time) (T u) (D u) g)
    (ImmDual.prices (fun _ => z.time) g)

theorem budRole : (frame u t z g a B').role (D u) = .minus := by simp [frame]

theorem realRole (i : Nat) (hi : i ∈ ends (lines u)) :
    (frame u t z g a B').role i = (ParityGrowth.frame u t.B z.h z.forest).role i :=
  if_neg (fun e => fresh u i (.inr e) hi)

theorem sender (i : Nat) :
    (frame u t z g a B').role i = .plus ↔ (ParityGrowth.frame u t.B z.h z.forest).role i = .plus := by
  by_cases eq : i = D u
  · subst i
    rw [budRole]
    exact ⟨fun h => by contradiction,fun h => (fresh u (D u) (.inr rfl)
      (ParityGrowth.live u t.B z.h z.forest _ h)).elim⟩
  simp only [frame,if_neg eq]

theorem tip : (frame u t z g a B').block (T u) = g/2 := by simp [frame]

theorem bud : (frame u t z g a B').block (D u) = g/2 := by simp [frame]

theorem names (i : Nat) (hi : i ∈ ends (lines u)) : (frame u t z g a B').block i = i/2 :=
  if_neg (fun e => fresh u i e hi)

omit [Field F] [DecidableEq F] in
theorem old_depth (ks : List Nat) (hk : g/2 ∉ ks) (i : Nat) :
    depth (ImmDual.sets S (T u) g a) (ImmDual.prices (fun _ => z.time) g) ks i =
      depth S (fun _ => z.time) ks i := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have ne : k ≠ g/2 := fun e => hk (List.mem_cons.mpr (.inl e.symm))
    rw [depth,depth,ih (by grind)]
    simp only [ImmDual.sets,ImmDual.prices,if_neg ne]

variable [LE P] {t z g a} {r : Nat} (b : Ready u t z r g a) (xs : List Nat)

include b in
theorem effective (i : Nat) (hi : i ∈ ends (lines u)) :
    (frame u t z g a xs).h i = z.h i := by
  have fr : g/2 ∉ cuts u t := by
    intro hk
    have := b.off _ hk g (by simp)
    simp [S] at this
  have ti : i ≠ T u := fun e => fresh u i (.inl e) hi
  have di : i ≠ D u := fun e => fresh u i (.inr e) hi
  simp only [frame,ParityProgressWitness.height,ImmDual.height,if_neg ti,if_neg di,depth,
    old_depth u z g a _ fr]
  unfold physical
  simp only [ImmDual.prices,↓reduceIte]
  split <;> grind

include b in
theorem compat : ImmUnits.Compat u t.B z.h z.forest g (D u) (frame u t z g a xs) := by
  refine ⟨sender u t z g a xs,effective u b xs,names u t z g a xs,?_,b.data.gate,⟨r,b.data.parent⟩⟩
  have := axis u _ b.data.memG
  have := large u (D u) (.inr rfl)
  omega

include b in
theorem confined (k : Nat) (hk : k ∈ cuts u t) (i : Nat) (hi : S k i = true) :
    (frame u t z g a xs).block i = k := by
  have ti : i ≠ T u := fun e => Bool.false_ne_true ((b.off k hk i (by simp [e])).symm.trans hi)
  have di : i ≠ D u := fun e => Bool.false_ne_true ((b.off k hk i (by simp [e])).symm.trans hi)
  simp only [S,decide_eq_true_eq] at hi
  simp [frame,ti,di,hi]

include b in
theorem group (k : Nat) (hk : k ∈ g/2::cuts u t) (i j : Nat)
    (hi : ImmDual.sets S (T u) g a k i = true)
    (hj : ImmDual.sets S (T u) g a k j = true) :
    (frame u t z g a xs).block i = (frame u t z g a xs).block j := by
  have own (x : Nat) (m : ImmDual.sets S (T u) g a k x = true) :
      (frame u t z g a xs).block x = k := by
    by_cases e : k = g/2
    · subst k
      simp only [ImmDual.sets,↓reduceIte,ImmDual.inside,decide_eq_true_eq] at m
      rcases m with rfl|rfl|rfl
      · exact tip _ _ _ _ _ _
      · exact names u _ _ _ _ _ _ b.data.memG
      · exact (names u _ _ _ _ _ _ b.data.memA).trans b.data.together.symm
    · rw [ImmDual.sets,if_neg e] at m
      exact confined u b xs _ ((List.mem_cons.mp hk).resolve_left e) _ m
  exact (own i hi).trans (own j hj).symm

#print axioms budRole
#print axioms realRole
#print axioms sender
#print axioms tip
#print axioms bud
#print axioms names
#print axioms old_depth
#print axioms effective
#print axioms compat
#print axioms confined
#print axioms group
end ImmFrame
