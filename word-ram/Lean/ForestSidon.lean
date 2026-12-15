import Std

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
# Distinguishing senders by their terminal digits

The type V ranges only over current senders. K labels their units and
D labels digits. An output is distinguished from the other outputs of
its unit on that unit's digits. Only strictly deeper terminals can use
another unit's digits. A sender without a marked terminal is allowed
at a unique root unit, as needed in internal searches.

No assumption here separates sums of signatures. Distinct units are
required within each competing pair. The statements concern equality
of digits after removing the common offset in the heights.
-/
namespace ForestSidon

structure Model (V K D : Type) where
  unit : V → K
  depth : K → Nat
  digit : V → D → Int
  owns : K → D → Prop
  off : ∀ x k, unit x ≠ k → depth (unit x) ≤ depth k →
    ∀ i, owns k i → digit x i = 0
  distinguish : ∀ x y, unit x = unit y →
    (∀ i, owns (unit x) i → digit x i = digit y i) → x = y
  unmarked : ∀ x, (∀ i, owns (unit x) i → digit x i = 0) →
    depth (unit x) = 0 ∧ ∀ y, depth (unit y) = 0 → unit y = unit x

variable {V K D : Type} (m : Model V K D) {a b c d : V}

/-- A terminal of greatest depth in a cross-unit pair has a witness.
If it were the unmarked internal root, its partner would be in that
same root unit. -/
theorem witness (l : m.unit a ≠ m.unit b) (le : m.depth (m.unit b) ≤ m.depth (m.unit a)) :
    ∃ i, m.owns (m.unit a) i ∧ m.digit a i ≠ 0 := by
  apply Classical.byContradiction
  intro bad
  have z : ∀ i, m.owns (m.unit a) i → m.digit a i = 0 :=
    fun i hi => Classical.byContradiction (fun nz => bad ⟨i,hi,nz⟩)
  have ⟨zero,only⟩ := m.unmarked a z
  exact l (only b (by omega)).symm

theorem distinct (l : m.unit a ≠ m.unit b) (le : m.depth (m.unit b) ≤ m.depth (m.unit a))
    (eq : ∀ i, m.digit a i = m.digit b i) : False := by
  obtain ⟨i,hi,nz⟩ := witness m l le
  exact nz ((eq i).trans (m.off b _ l.symm le i hi))

theorem injective (eq : ∀ i, m.digit a i = m.digit b i) : a = b := by
  by_cases same : m.unit a = m.unit b
  · exact m.distinguish a b same (fun i _ => eq i)
  rcases Nat.le_total (m.depth (m.unit b)) (m.depth (m.unit a)) with le|le
  · exact (distinct m same le eq).elim
  exact (distinct m (Ne.symm same) le (fun i => (eq i).symm)).elim

/-- If a deepest terminal unit occurs on both sides, its output is
forced on the owned digits. Cancel that output on the full digit set. -/
theorem cancel (l : m.unit a ≠ m.unit b) (r : m.unit c ≠ m.unit d)
    (eq : ∀ i, m.digit a i + m.digit b i = m.digit c i + m.digit d i)
    (ab : m.depth (m.unit b) ≤ m.depth (m.unit a))
    (ad : m.depth (m.unit d) ≤ m.depth (m.unit a))
    (same : m.unit a = m.unit c) : a = c ∧ b = d := by
  have h : a = c := by
    apply m.distinguish a c same
    intro i hi
    have e := eq i
    rw [m.off b _ l.symm ab i hi,
      m.off d (m.unit a) (by rw [same]; exact r.symm) ad i hi] at e
    omega
  refine ⟨h,injective m ?_⟩
  intro i
  have e := eq i
  rw [h] at e
  omega

theorem deepest (l : m.unit a ≠ m.unit b) (r : m.unit c ≠ m.unit d)
    (eq : ∀ i, m.digit a i + m.digit b i = m.digit c i + m.digit d i)
    (ab : m.depth (m.unit b) ≤ m.depth (m.unit a))
    (ac : m.depth (m.unit c) ≤ m.depth (m.unit a))
    (ad : m.depth (m.unit d) ≤ m.depth (m.unit a)) :
    a = c ∧ b = d ∨ a = d ∧ b = c := by
  by_cases left : m.unit a = m.unit c
  · exact .inl (cancel m l r eq ab ad left)
  by_cases right : m.unit a = m.unit d
  · exact .inr (cancel m l r.symm (fun i => (eq i).trans (Int.add_comm _ _)) ab ac right)
  obtain ⟨i,hi,nz⟩ := witness m l ab
  have e := eq i
  rw [m.off b _ l.symm ab i hi,m.off c _ (Ne.symm left) ac i hi,m.off d _ (Ne.symm right) ad i hi] at e
  omega

theorem leftDeepest (l : m.unit a ≠ m.unit b) (r : m.unit c ≠ m.unit d)
    (eq : ∀ i, m.digit a i + m.digit b i = m.digit c i + m.digit d i)
    (le : max (m.depth (m.unit c)) (m.depth (m.unit d)) ≤
          max (m.depth (m.unit a)) (m.depth (m.unit b))) :
    a = c ∧ b = d ∨ a = d ∧ b = c := by
  rcases Nat.le_total (m.depth (m.unit b)) (m.depth (m.unit a)) with ab|ba
  · exact deepest m l r eq ab (by omega) (by omega)
  rcases deepest m l.symm r (fun i => (Int.add_comm _ _).trans (eq i))
      ba (by omega) (by omega) with e|e
  · exact .inr e.symm
  exact .inl e.symm

theorem sidon (l : m.unit a ≠ m.unit b) (r : m.unit c ≠ m.unit d)
    (eq : ∀ i, m.digit a i + m.digit b i = m.digit c i + m.digit d i) :
    a = c ∧ b = d ∨ a = d ∧ b = c := by
  rcases Nat.le_total (max (m.depth (m.unit c)) (m.depth (m.unit d)))
      (max (m.depth (m.unit a)) (m.depth (m.unit b))) with le|le
  · exact leftDeepest m l r eq le
  rcases leftDeepest m r l (fun i => (eq i).symm) le with e|e
  · exact .inl ⟨e.1.symm,e.2.symm⟩
  exact .inr ⟨e.2.symm,e.1.symm⟩

#print axioms witness
#print axioms distinct
#print axioms injective
#print axioms cancel
#print axioms deepest
#print axioms leftDeepest
#print axioms sidon
end ForestSidon
