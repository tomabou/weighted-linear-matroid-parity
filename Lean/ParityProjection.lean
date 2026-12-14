import Std

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
The trial-prefix lemma and its equality case, for arbitrary sequences of
interleaved row and column updates. Times here are *twice* the times in the
paper. No division of prices and no Archimedean assumption are needed.
The watch mask singles out entries between distinct blocks. Incoming donor
feasibility and uniqueness of a tight positive parent are local hypotheses
in the actual state at the instant of each update.
-/
namespace ParityProjection
open Lean.Grind
variable {V F P : Type} [DecidableEq V] [Field F]
variable [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P]
  [OrderedAdd P]

structure Op (V : Type) where
  row : Bool
  d : V
  y : V
  r : V

def atTime (h : V → P) (e : Op V) := h e.y - h e.d

def col (A : V → V → F) (e : Op V) (i j : V) : F :=
  if j = e.y then A i j - (A e.r e.y / A e.r e.d)*A i e.d else A i j

def turn (A : V → V → F) (i j : V) := A j i

def perform (A : V → V → F) (e : Op V) :=
  if e.row then turn (col (turn A) e) else col A e

def Guard (h : V → P) (W : V → V → Prop) (A : V → V → F) (e : Op V) :=
  A e.r e.d ≠ 0 ∧ h e.r + h e.d = 0 ∧
  ∀ i, W i e.y → A i e.d ≠ 0 →
    0 ≤ h i + h e.d ∧ (h i + h e.d = 0 → i = e.r)

def Legal (h : V → P) (W : V → V → Prop) (A : V → V → F) (e : Op V) :=
  if e.row then Guard h (fun i j => W j i) (turn A) e else Guard h W A e

def parent (e : Op V) : V × V := if e.row then (e.y,e.r) else (e.r,e.y)

theorem clears (A : V → V → F) (e : Op V) (hn : A e.r e.d ≠ 0) :
    col A e e.r e.y = 0 := by
  simp only [col, ↓reduceIte]
  have hi := Field.mul_inv_cancel hn
  rw [Field.div_eq_mul_inv]
  grind

theorem col_effect {h : V → P} {W : V → V → Prop} {A : V → V → F} {e : Op V}
    {i j : V} (g : Guard h W A e) (hw : W i j)
    (hc : col A e i j ≠ A i j) :
    atTime h e ≤ h i + h j ∧ (h i + h j = atTime h e → col A e i j = 0) := by
  have hj : j = e.y := by
    apply Classical.byContradiction
    intro hn
    exact hc (by simp [col,hn])
  subst j
  have nz : A i e.d ≠ 0 := by
    intro hz
    apply hc
    simp only [col, ↓reduceIte, hz]
    grind
  obtain ⟨h₁,h₂⟩ := g.2.2 i hw nz
  unfold atTime
  constructor
  · grind
  · intro ht
    rw [h₂ (by grind)]
    exact clears _ _ g.1

theorem effect {h : V → P} {W : V → V → Prop} {A : V → V → F} {e : Op V}
    {i j : V} (g : Legal h W A e) (hw : W i j)
    (hc : perform A e i j ≠ A i j) :
    atTime h e ≤ h i + h j ∧ (h i + h j = atTime h e → perform A e i j = 0) := by
  cases hr : e.row with
  | false =>
    simp only [Legal, perform,hr,Bool.false_eq_true,↓reduceIte] at g hc ⊢
    exact col_effect g hw hc
  | true =>
    simp only [Legal, perform,hr,↓reduceIte] at g hc ⊢
    have step := col_effect (i:=j) (j:=i) g hw hc
    change atTime h e ≤ h i + h j ∧
      (h i + h j = atTime h e → col (turn A) e j i = 0)
    grind

theorem hit {h : V → P} {W : V → V → Prop} {A : V → V → F} {e : Op V}
    (g : Legal h W A e) : perform A e (parent e).1 (parent e).2 = 0 ∧
    h (parent e).1 + h (parent e).2 = atTime h e := by
  cases hr : e.row <;> simp only [parent, perform, Legal, hr, Bool.false_eq_true,
    ↓reduceIte, atTime] at g ⊢
  · exact ⟨clears A e g.1, by have := g.2.1; grind⟩
  · exact ⟨clears (turn A) e g.1, by have := g.2.1; grind⟩

inductive Trace (h : V → P) (W : V → V → Prop) :
    (V → V → F) → List (Op V) → Prop where
  | nil (A) : Trace h W A []
  | cons {A e es} : Legal h W A e → (∀ f ∈ es, atTime h e ≤ atTime h f) →
      Trace h W (perform A e) es → Trace h W A (e::es)

def runAll (A : V → V → F) (es : List (Op V)) := es.foldl perform A

variable [DecidableLE P]

def trial (h : V → P) (u : P) (A : V → V → F) : List (Op V) → (V → V → F)
  | [] => A
  | e::es => if atTime h e ≤ u then trial h u (perform A e) es else A

variable {h : V → P} {W : V → V → Prop} {A : V → V → F}
    {es : List (Op V)} {i j : V}

omit [DecidableLE P] in
theorem earlier (tr : Trace h W A es) (hw : W i j)
    (hlt : ∀ e ∈ es, h i + h j < atTime h e) :
    runAll A es i j = A i j := by
  induction tr with
  | nil => rfl
  | @cons A e es g _ _ ih =>
    change runAll (perform A e) es i j = _
    rw [ih (fun f hf => hlt f (List.mem_cons_of_mem e hf))]
    apply Classical.byContradiction
    intro hc
    have := (effect g hw hc).1
    have := hlt e List.mem_cons_self
    grind

theorem clip (tr : Trace h W A es) (hw : W i j)
    (u : P) (hvis : h i + h j ≤ u) :
    trial h u A es i j = runAll A es i j := by
  induction tr with
  | nil => rfl
  | @cons A e es g ho ht ih =>
    rw [trial]
    split
    · exact ih
    · rename_i hg
      have hall : ∀ f ∈ e::es, h i + h j < atTime h f := by
        intro f hf
        rcases List.mem_cons.mp hf with heq|hf
        · subst f; grind
        · have := ho f hf; grind
      exact (earlier (.cons g ho ht) hw hall).symm

omit [DecidableLE P] in
theorem stays_zero (tr : Trace h W A es) (hw : W i j)
    (hl : ∀ e ∈ es, h i + h j ≤ atTime h e) (hz : A i j = 0) :
    runAll A es i j = 0 := by
  induction tr with
  | nil => exact hz
  | @cons A e es g _ _ ih =>
    apply ih (fun f hf => hl f (List.mem_cons_of_mem e hf))
    by_cases hc : perform A e i j = A i j
    · exact hc.trans hz
    obtain ⟨h1,h2⟩ := effect g hw hc
    have := hl e List.mem_cons_self
    exact h2 (by grind)

omit [DecidableLE P] in
theorem full_clear (tr : Trace h W A es) {f : Op V} (hf : f ∈ es)
    (hw : W (parent f).1 (parent f).2) :
    runAll A es (parent f).1 (parent f).2 = 0 := by
  induction tr with
  | nil => simp at hf
  | @cons A e es g ho ht ih =>
    rcases List.mem_cons.mp hf with heq|hf
    · subst f
      obtain ⟨hz,he⟩ := hit g
      change runAll (perform A e) es _ _ = _
      exact stays_zero ht hw (fun z hmem => by rw [he]; exact ho z hmem) hz
    · exact ih hf

theorem trial_clear (tr : Trace h W A es) {f : Op V} (hf : f ∈ es)
    (hw : W (parent f).1 (parent f).2) (u : P)
    (hvis : h (parent f).1 + h (parent f).2 ≤ u) :
    trial h u A es (parent f).1 (parent f).2 = 0 :=
  (clip tr hw u hvis).trans (full_clear tr hf hw)

#print axioms clears
#print axioms col_effect
#print axioms effect
#print axioms hit
#print axioms earlier
#print axioms clip
#print axioms stays_zero
#print axioms full_clear
#print axioms trial_clear
end ParityProjection
