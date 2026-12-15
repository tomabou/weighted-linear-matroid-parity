import ParityInsert

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Algebra of the immediate enclosure of a single two-gate line. -/
namespace ImmMatrix
open Lean.Grind ParityProjection ParityInsert ParityBud ParityBridge
variable {F V R : Type} [Field F] {M K : V → V → F} {B N D E : List V}
  {r g a t d i j : V} {A : R → V → F} {rs : List R}

structure Data (M : V → V → F) (B N : List V) (r g a t d : V) : Prop where
  support : ∀ i j, M i j ≠ 0 → i ∈ B ∧ j ∈ N
  row : r ∈ B
  left : g ∈ N
  right : a ∈ N
  ne : g ≠ a
  rg : M r g ≠ 0
  ra : M r a ≠ 0
  freshT : t ∉ B
  freshD : d ∉ N

variable [DecidableEq V]

def coef (M : V → V → F) (r g a j : V) := if j=g ∨ j=a then M r j/M r g else 0

def L (M : V → V → F) (r g a t d i j : V) :=
  if i=t then if j=d then 1 else -coef M r g a j
  else if j=d then M i g else M i j - coef M r g a j * M i g

variable (h : Data M B N r g a t d)

theorem td (M : V → V → F) (r g a t d : V) : L M r g a t d t d = 1 :=
  by simp [L]

theorem pivot (M : V → V → F) (r g a t d : V) : L M r g a t d t d ≠ 0 :=
  by rw [td]; grind

theorem bud (hi : i ≠ t) : L M r g a t d i d = M i g :=
  by simp [L,hi]

theorem tip (hj : j ≠ d) : L M r g a t d t j = -coef M r g a j :=
  by simp [L,hj]

theorem entry (hi : i ≠ t) (hj : j ≠ d) :
    L M r g a t d i j = M i j - coef M r g a j * M i g :=
  by simp [L,hi,hj]

theorem untouched (hi : i ≠ t) (hj : j ≠ d) (ng : j ≠ g) (na : j ≠ a) :
    L M r g a t d i j = M i j := by
  rw [entry hi hj]
  simp only [coef,if_neg (show ¬ (j=g ∨ j=a) by grind)]
  grind

theorem recover (hi : i ≠ t) (hj : j ≠ d) :
    schur (L M r g a t d) t d i j = M i j := by
  rw [schur,entry hi hj,tip hj,td,bud hi,Field.div_eq_mul_inv]
  have := Field.mul_inv_cancel (pivot M r g a t d)
  rw [td] at this
  grind

include h

omit [DecidableEq V] in
theorem rt : r ≠ t := fun e => h.freshT (e ▸ h.row)

omit [DecidableEq V] in
theorem gd : g ≠ d := fun e => h.freshD (e ▸ h.left)

omit [DecidableEq V] in
theorem ad : a ≠ d := fun e => h.freshD (e ▸ h.right)

theorem rd : L M r g a t d r d ≠ 0 := by rw [bud (rt h)]; exact h.rg

theorem cg : coef M r g a g = 1 := by
  simp [coef,Field.div_eq_mul_inv,Field.mul_inv_cancel h.rg]

theorem ca : coef M r g a a ≠ 0 := by
  simp only [coef,or_true,↓reduceIte,Field.div_eq_mul_inv]
  have := Field.mul_inv_cancel h.rg
  have := h.ra
  grind

theorem tg : L M r g a t d t g ≠ 0 := by
  rw [tip (gd h),cg h]
  grind

theorem ta : L M r g a t d t a ≠ 0 := by
  rw [tip (ad h)]
  have := ca h
  grind

theorem zero_g (hi : i ≠ t) : L M r g a t d i g = 0 := by
  rw [entry hi (gd h),cg h]; grind

theorem zero_a : L M r g a t d r a = 0 := by
  rw [entry (rt h) (ad h),coef,if_pos (.inr rfl),Field.div_eq_mul_inv]
  have := Field.mul_inv_cancel h.rg
  grind

theorem tip_iff : L M r g a t d t j ≠ 0 ↔ j = g ∨ j = a ∨ j = d := by
  constructor
  · intro nz
    by_cases eq : j = d
    · exact .inr (.inr eq)
    rw [tip eq,coef] at nz
    split at nz <;> grind
  · rintro (rfl|rfl|rfl)
    · exact tg h
    · exact ta h
    · exact pivot _ _ _ _ _ _

theorem support (i j : V) (nz : L M r g a t d i j ≠ 0) : i ∈ t::B ∧ j ∈ d::N := by
  by_cases tr : i = t
  · subst i
    refine ⟨List.mem_cons_self,?_⟩
    rcases (tip_iff h).mp nz with e|e|e
    · exact List.mem_cons_of_mem _ (e.symm ▸ h.left)
    · exact List.mem_cons_of_mem _ (e.symm ▸ h.right)
    · exact List.mem_cons.mpr (.inl e)
  by_cases dc : j = d
  · subst j
    rw [bud tr] at nz
    exact ⟨List.mem_cons_of_mem _ (h.support _ _ nz).1,List.mem_cons_self⟩
  rw [entry tr dc] at nz
  apply And.intro
  · apply List.mem_cons_of_mem
    by_cases a : M i j ≠ 0
    · exact (h.support _ _ a).1
    exact (h.support i g (by grind)).1
  · apply List.mem_cons_of_mem
    by_cases b : M i j ≠ 0
    · exact (h.support _ _ b).2
    unfold coef at nz
    have := h.support
    have l := h.left
    have k := h.right
    split at nz <;> grind

theorem support_append (i j : V) (nz : L M r g a t d i j ≠ 0) :
    i ∈ B++[t] ∧ j ∈ N++[d] := by
  obtain ⟨x,y⟩ := support h _ _ nz
  simp only [List.mem_append,List.mem_cons] at *
  grind

theorem old (hi : i ≠ t) (hj : j ≠ d) (nz : L M r g a t d i j ≠ 0) :
    M i j ≠ 0 ∨ (j = a ∧ M i g ≠ 0) := by
  by_cases x : M i j = 0
  · have ne : j ≠ g := fun e => nz (e.symm ▸ zero_g h hi)
    rw [entry hi hj,x,coef] at nz
    split at nz <;> grind
  · exact .inl x

theorem schur_eq : schur (L M r g a t d) t d = M := by
  funext x y
  by_cases hx : x = t
  · subst x
    have hz : M t y = 0 := by
      by_cases e : M t y = 0
      · exact e
      exact False.elim (h.freshT (h.support _ _ e).1)
    rw [hz,schur,td,Field.div_eq_mul_inv]
    have := Field.mul_inv_cancel (pivot M r g a t d)
    rw [td] at this
    grind
  by_cases hy : y = d
  · subst y
    have hz : M x d = 0 := by
      by_cases e : M x d = 0
      · exact e
      exact False.elim (h.freshD (h.support _ _ e).2)
    rw [hz,schur,td,Field.div_eq_mul_inv]
    have := Field.mul_inv_cancel (pivot M r g a t d)
    rw [td] at this
    grind
  exact recover hx hy

omit h [DecidableEq V] in
theorem turn_schur (M : V → V → F) (d t : V) :
    schur (turn M) d t = turn (schur M t d) := by
  funext i j
  simp only [schur,turn,Field.div_eq_mul_inv]
  grind

theorem schur_turn : schur (turn (L M r g a t d)) d t = turn M := by
  rw [turn_schur,schur_eq h]

theorem rep (base : Represents A rs B N [] [] M K) :
    let C := L M r g a t d
    Represents A rs B N [t] [d] C (extendK C K t d []) := by
  apply ParityInsert.insert (pivot M r g a t d) (by simp)
  rw [schur_eq h]
  exact base

theorem rep_turn (base : Represents A rs N B [] [] (turn M) K) :
    let C := turn (L M r g a t d)
    Represents A rs N B [d] [t] C (extendK C K d t []) := by
  intro C
  have hp : C d t ≠ 0 := pivot M r g a t d
  apply ParityInsert.insert hp (by simp)
  rw [show schur C d t = turn M from schur_turn h]
  exact base

omit h in
theorem rep_row (z : Data (turn M) N B r g a t d)
    (base : Represents A rs B N [] [] M K) :
    let C := turn (L (turn M) r g a t d)
    Represents A rs B N [d] [t] C (extendK C K d t []) :=
  rep_turn z base

theorem support_turn (i j : V) (nz : turn (L M r g a t d) i j ≠ 0) :
    i ∈ N++[d] ∧ j ∈ B++[t] :=
  (support_append h _ _ nz).symm

omit h in
theorem rep_more {X Y : List V}
    (z : Data M X Y r g a t d) (fresh : d ∉ E) (base : Represents A rs B N D E M K) :
    let C := L M r g a t d
    Represents A rs B N (t::D) (d::E) C (extendK C K t d E) := by
  apply ParityInsert.insert (pivot M r g a t d) fresh
  rw [schur_eq z]
  exact base

omit h in
theorem rep_more_row {X Y : List V}
    (z : Data (turn M) Y X r g a t d) (fresh : t ∉ E) (base : Represents A rs B N D E M K) :
    let C := turn (L (turn M) r g a t d)
    Represents A rs B N (d::D) (t::E) C (extendK C K d t E) := by
  intro C
  have hp : C d t ≠ 0 := pivot (turn M) r g a t d
  apply ParityInsert.insert hp fresh
  rw [show schur C d t = turn (turn M) from schur_turn z]
  exact base

#print axioms td
#print axioms pivot
#print axioms bud
#print axioms tip
#print axioms entry
#print axioms untouched
#print axioms recover
#print axioms rt
#print axioms gd
#print axioms ad
#print axioms rd
#print axioms cg
#print axioms ca
#print axioms tg
#print axioms ta
#print axioms zero_g
#print axioms zero_a
#print axioms tip_iff
#print axioms support
#print axioms support_append
#print axioms old
#print axioms schur_eq
#print axioms turn_schur
#print axioms schur_turn
#print axioms rep
#print axioms rep_turn
#print axioms rep_row
#print axioms support_turn
#print axioms rep_more
#print axioms rep_more_row
end ImmMatrix
