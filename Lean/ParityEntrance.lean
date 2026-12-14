import ParityBud
import ParityWalk

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
# Two possible receiving ports at a normal contraction

Fix the orientation in which r is an exterior row. Transpose for the other
orientation. The weighted tight part of the whole crossing rectangle is a
Schur update of the old tight part. This includes equal-only corrections.
Results apply before the next change of prices or of the nonzero cuts.
-/
namespace ParityEntrance
open Lean.Grind ParityBud
variable {V K P F : Type} {H : V → Prop} {S : K → V → Bool} {cs : List K}
variable {r z g y a b : V}

def Nested (H : V → Prop) (s : V → Bool) :=
  (∀ i, s i = true → H i) ∨ (∀ i, H i → s i = true) ∨ (∀ i, H i → s i = false)

theorem one_side {s : V → Bool} (h : Nested H s) (hr : ¬ H r) (hz : ¬ H z)
    (hg : H g) (hy : H y) : s z = s r ∨ s g = s y := by
  rcases h with sub|sup|dis
  · left
    have n1 : s z ≠ true := fun e => hz (sub z e)
    have n2 : s r ≠ true := fun e => hr (sub r e)
    simp_all
  · exact .inr ((sup g hg).trans (sup y hy).symm)
  · exact .inr ((dis g hg).trans (dis y hy).symm)

variable [IntModule P] {w : K → P} {Q : V → V → P} {h : V → P}

def Rect (Q : V → V → P) (r g z y : V) :=
  Q z g + Q r y = Q r g + Q z y

theorem rectangle (nest : ∀ j ∈ cs, Nested H (S j)) (hr : ¬ H r) (hz : ¬ H z)
    (hg : H g) (hy : H y) : Rect (sep S w cs) r g z y := by
  unfold Rect
  induction cs with
  | nil => simp [sep]
  | cons j js ih =>
    have he := one_side (nest j List.mem_cons_self) hr hz hg hy
    have hi := ih (fun i hh => nest i (List.mem_cons_of_mem _ hh))
    simp only [sep]
    rcases he with hx|hx <;> rw [hx] <;> grind

variable [Field F] [DecidableEq P] {A : V → V → F}

def tight (Q : V → V → P) (h : V → P) (A : V → V → F) (z y : V) :=
  if Q z y = h z + h y then A z y else 0

def pivot (Q : V → V → P) (h : V → P) (A : V → V → F) (r g : V) :=
  Q r g = h r + h g ∧ A r g ≠ 0

def partialStep (Q : V → V → P) (h : V → P) (A : V → V → F) (r g z y : V) :=
  if Q r y = h r + h y then schur A r g z y else A z y

omit [DecidableEq P] in
theorem swap (hp : A r a ≠ 0) (hq : A r b ≠ 0) :
    schur A r b z y = schur A r a z y - (A r y / A r b) * schur A r a z b := by
  simp only [schur,Field.div_eq_mul_inv]
  have := Field.mul_inv_cancel hq
  have := Field.mul_inv_cancel hp
  grind

omit [DecidableEq P] in
theorem clear (hp : A r g ≠ 0) :
    schur A r g r y = 0 ∧ schur A r g z g = 0 := by
  simp only [schur,Field.div_eq_mul_inv]
  have := Field.mul_inv_cancel hp
  grind

variable [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

omit [DecidableEq P] in
theorem flow (feas : Feasible Q h A) (rect : Rect Q r g z y)
    (hp : pivot Q h A r g) (hx : A z g ≠ 0) (hy : A r y ≠ 0) :
    Q z y ≤ h z + h y ∧
    (Q z y = h z + h y ↔ Q z g = h z + h g ∧ Q r y = h r + h y) := by
  have := feas z g hx
  have := feas r y hy
  unfold Rect at rect
  have := hp.1
  grind

omit [DecidableEq P] in
theorem feasible (feas : Feasible Q h A) (rect : Rect Q r g z y)
    (hp : pivot Q h A r g) (hz : schur A r g z y ≠ 0) :
    Q z y ≤ h z + h y := by
  by_cases old : A z y = 0
  · have hx : A z g ≠ 0 := by
      intro h0
      simp only [schur,old,h0,Field.div_eq_mul_inv] at hz
      grind
    have hy : A r y ≠ 0 := by
      intro h0
      simp only [schur,old,h0,Field.div_eq_mul_inv] at hz
      grind
    exact (flow feas rect hp hx hy).1
  · exact feas _ _ old

theorem exchange (feas : Feasible Q h A) (rect : Rect Q r g z y)
    (hp : pivot Q h A r g) :
    tight Q h (schur A r g) z y = schur (tight Q h A) r g z y ∧
    tight Q h (partialStep Q h A r g) z y = schur (tight Q h A) r g z y := by
  by_cases hx : A z g = 0
  · simp only [partialStep,schur,tight,hx,Field.div_eq_mul_inv]
    grind
  by_cases hy : A r y = 0
  · simp only [partialStep,schur,tight,hy,Field.div_eq_mul_inv]
    grind
  have line := (flow feas rect hp hx hy).2
  simp only [tight,partialStep,schur,if_pos hp.1,Field.div_eq_mul_inv]
  grind

theorem unaffected (feas : Feasible Q h A) (rect : Rect Q r g z y)
    (hp : pivot Q h A r g)
    (stop : tight Q h A z g = 0 ∨ tight Q h A r y = 0) :
    tight Q h (partialStep Q h A r g) z y = tight Q h A z y := by
  rw [(exchange feas rect hp).2,schur,Field.div_eq_mul_inv]
  grind

theorem delta (feas : Feasible Q h A)
    (ra : Rect Q r a z y) (rb : Rect Q r b z y) (rc : Rect Q r a z b)
    (pa : pivot Q h A r a) (pb : pivot Q h A r b) :
    tight Q h (partialStep Q h A r b) z y =
      tight Q h (partialStep Q h A r a) z y -
      (tight Q h A r y / tight Q h A r b) * tight Q h (partialStep Q h A r a) z b := by
  rw [(exchange feas rb pb).2,(exchange feas ra pa).2,(exchange feas rc pa).2]
  apply swap <;> simp [tight,pa.1,pb.1,pa.2,pb.2]


omit [DecidableEq P] [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P]
    [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem adjacent (rank : V → Nat) (unique : ∀ i j, rank i = rank j → i = j)
    (near : rank a + 1 = rank b ∨ rank b + 1 = rank a)
    (pick : g = a ∨ g = b)
    {x u : V} (before : rank b ≤ rank y) (lo : rank y ≤ rank x)
    (mid : rank x ≤ rank u) (hi : rank u ≤ rank a)
    (hx : x ≠ g) (hu : u ≠ g) : x = u := by
  apply Classical.byContradiction
  intro ne
  have n1 : rank x ≠ rank g := fun he => hx (unique _ _ he)
  have n2 : rank u ≠ rank g := fun he => hu (unique _ _ he)
  have n3 : rank x ≠ rank u := fun he => ne (unique _ _ he)
  rcases pick with h|h <;> subst g <;> omega

open ParityForecast ParityWalk

def select (s : V → Cell F V) (a b : V) :=
  if (s a).flag then a else if (s b).flag then b else a

/- A candidate may be rejected by flag selection. The internal tip
row has the same support under either choice. -/
omit [IntModule P] [DecidableEq P] [LE P] [LT P] [Std.IsLinearOrder P]
    [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem tip_zero {u v : F} (hv : v ≠ 0) : u / v = 0 ↔ u = 0 := by
  rw [Field.div_eq_mul_inv]
  have := Field.mul_inv_cancel hv
  grind

def Protected (T : V → V → F) (H : V → Prop) (r a b z y : V) :=
  (¬H z ∧ H y) ∧ ((T z a = 0 ∧ T z b = 0) ∨ T r y = 0)

variable [DecidableEq V] [DecidableEq F]

/-- The actual choice made by the mark-based evaluator. No hypotheses
about which entrance is marked or which branch the traversal took. -/
theorem legal_choice {ops : List (Op V F)} {ps : List V}
    {leaf : V → Prop} {legs : List (Leg V)}
    (seed : ∀ i, leaf i → i ∈ ps)
    (walk : Walk leaf ops legs) (fork : Fork a b legs)
    (nest : ∀ j ∈ cs, Nested H (S j)) (hr : ¬H r) (ha : H a) (hb : H b)
    (feas : Feasible (sep S w cs) h A)
    (pa : pivot (sep S w cs) h A r a) (pb : pivot (sep S w cs) h A r b)
    (d : V) (witness : Bool) :
    let s := ops.foldl step (initial ps)
    let c := select s a b
    let new := step s (.pivot d a b witness)
    let T := tight (sep S w cs) h A
    let T' := tight (sep S w cs) h (partialStep (sep S w cs) h A r c)
    (c = a ∨ c = b) ∧ new d = s c ∧ Good ps (new d) ∧
    pivot (sep S w cs) h A r c ∧
    (∀ i, T r i / T r c = 0 ↔ T r i = 0) ∧
    (∀ i, H i → T' r i = 0) ∧ (∀ j, ¬ H j → T' j c = 0) ∧
    (∀ j i, Protected T H r a b j i → T' j i = T j i) := by
  intro s c new T T'
  have pick : c = a ∨ c = b := by
    unfold c select
    by_cases fa : (s a).flag = true <;> by_cases fb : (s b).flag = true <;> simp [fa,fb]
  have he : new d = s c := by
    simp only [new,step,dest,if_true,value,choose,c,select]
    by_cases fa : (s a).flag = true <;> by_cases fb : (s b).flag = true <;> simp [fa,fb]
  have pc : pivot (sep S w cs) h A r c := pick.elim (fun e => e.symm ▸ pa) (fun e => e.symm ▸ pb)
  have inside : H c := pick.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)
  have hp : T r c ≠ 0 := by simp [T,tight,pc.1,pc.2]
  have certified : Good ps (new d) := by
    have hm : Good ps (s a) ∨ Good ps (s b) :=
      (fork_hit fork).imp (fun ha => safe seed walk ha) (fun hb => safe seed walk hb)
    have hs := ParityRoute.always_safe (initial_safe (R:=F) ps) ops
    change Good ps (step s (.pivot d a b witness) d)
    rw [step,if_pos (show d = dest (Op.pivot (R:=F) d a b witness) from rfl)]
    apply value_safe hs
    simp only [value,choose]
    rcases hm with hh|hh
    · rw [if_pos hh.1]; exact hh.1
    · split
      · assumption
      · rw [if_pos hh.1]; exact hh.1
  refine ⟨pick,he,certified,pc,fun _ => tip_zero hp,?_,?_,?_⟩
  · intro i hi
    exact ((exchange feas (rectangle nest hr hr inside hi) pc).2).trans
      (clear (z:=r) hp).1
  · intro j hj
    exact ((exchange feas (rectangle nest hr hj inside inside) pc).2).trans
      (clear (y:=c) hp).2
  · intro j i hji
    apply unaffected feas (rectangle nest hr hji.1.1 inside hji.1.2) pc
    exact hji.2.imp_left fun g => pick.elim (fun he => he.symm ▸ g.1) (fun he => he.symm ▸ g.2)

#print axioms one_side
#print axioms rectangle
#print axioms swap
#print axioms clear
#print axioms flow
#print axioms feasible
#print axioms exchange
#print axioms unaffected
#print axioms delta
#print axioms adjacent
#print axioms tip_zero
#print axioms legal_choice
end ParityEntrance
