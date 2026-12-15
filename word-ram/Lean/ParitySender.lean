import ParityBRDeepest

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Global uniqueness of a cross-unit collision in the entire current forest.
No prior separation of the arms or hypotheses on the search queue.
For entry edges, use the actual entrance and private digits of the unit.
-/
namespace ParitySender
open ParityGuard ParityRoute ParityUnits ParityForest
variable {V K L P : Type} {g : Frame V K P} [DecidableEq K]
  {i j x y : V}
  (F : Forest g L)

theorem same (hi : g.role i = .plus) (hx : g.role x = .plus)
    (eq : F.value (g.h i) = F.value (g.h x)) : i = x := by
  apply ParityBRSweep.identified F hi hx
  intro l hl
  have a : code ((paths F).coeff i) F.ls = F.value (g.h i) := (paths F).price i hi
  have b : code ((paths F).coeff x) F.ls = F.value (g.h x) := (paths F).price x hx
  apply same_digit hl ((paths F).bounded _ hi) ((paths F).bounded _ hx) _ (zero_shift _ _)
  rw [a,b]
  change F.value (g.h i) - F.value (g.h x) = 0
  omega

theorem maximal (hi : g.role i = .plus) (hj : g.role j = .plus)
    (hx : g.role x = .plus) (hy : g.role y = .plus)
    (sep : g.block i ≠ g.block j) (apart : g.block x ≠ g.block y)
    (dj : F.depth (g.block j) ≤ F.depth (g.block i))
    (dx : F.depth (g.block x) ≤ F.depth (g.block i))
    (dy : F.depth (g.block y) ≤ F.depth (g.block i))
    (eq : F.value (g.h i) + F.value (g.h j) = F.value (g.h x) + F.value (g.h y)) :
    (i = x ∧ j = y) ∨ (i = y ∧ j = x) := by
  let p := paths F
  have val : ∀ z, g.role z = .plus → code (p.coeff z) F.ls = F.value (g.h z) := p.price
  have diff : code (p.coeff i) F.ls - code (p.coeff x) F.ls =
      code (p.coeff y) F.ls - code (p.coeff j) F.ls := by
    rw [val _ hi,val _ hx,val _ hy,val _ hj]; omega
  have d := recover (p.bounded _ hi) (p.bounded _ hx) (p.bounded _ hy)
    (p.bounded _ hj) F.ls diff
  by_cases ne : g.block i = g.block y
  · have ex : g.block i ≠ g.block x := fun e => apart (e.symm.trans ne)
    have a : i = y := by
      apply ParityBRDeepest.top F hi hy dy
      intro l hl ho
      have h := d l hl
      change p.coeff i l = p.coeff y l
      have h₁ : p.coeff j l = 0 := ParityBRDeepest.off F hj dj sep l hl ho
      have h₂ : p.coeff x l = 0 := ParityBRDeepest.off F hx dx ex l hl ho
      omega
    exact .inr ⟨a,same F hj hx (by rw [a] at eq; omega)⟩
  · have a : i = x := by
      apply ParityBRDeepest.top F hi hx dx
      intro l hl ho
      have h := d l hl
      change p.coeff i l = p.coeff x l
      have h₁ : p.coeff j l = 0 := ParityBRDeepest.off F hj dj sep l hl ho
      have h₂ : p.coeff y l = 0 := ParityBRDeepest.off F hy dy ne l hl ho
      omega
    exact .inl ⟨a,same F hj hy (by rw [a] at eq; omega)⟩

theorem sidon (hi : g.role i = .plus) (hj : g.role j = .plus)
    (hx : g.role x = .plus) (hy : g.role y = .plus)
    (sep : g.block i ≠ g.block j) (apart : g.block x ≠ g.block y)
    (eq : F.value (g.h i) + F.value (g.h j) = F.value (g.h x) + F.value (g.h y)) :
    (i = x ∧ j = y) ∨ (i = y ∧ j = x) := by
  rcases Nat.le_total (max (F.depth (g.block x)) (F.depth (g.block y)))
      (max (F.depth (g.block i)) (F.depth (g.block j))) with e|e
  · rcases Nat.le_total (F.depth (g.block j)) (F.depth (g.block i)) with d|d
    · exact maximal F hi hj hx hy sep apart d (by omega) (by omega) eq
    · exact Or.symm ((maximal F hj hi hx hy sep.symm apart d
        (by omega) (by omega) (by omega)).imp And.symm And.symm)
  · rcases Nat.le_total (F.depth (g.block y)) (F.depth (g.block x)) with d|d
    · rcases maximal F hx hy hi hj apart sep d (by omega) (by omega) eq.symm with h|h
      · exact .inl ⟨h.1.symm,h.2.symm⟩
      · exact .inr ⟨h.2.symm,h.1.symm⟩
    · rcases maximal F hy hx hi hj apart.symm sep d (by omega) (by omega) (by omega) with h|h
      · exact .inr ⟨h.1.symm,h.2.symm⟩
      · exact .inl ⟨h.2.symm,h.1.symm⟩

variable (u : Units g L) {k : K} {p : Piece V u.ls} {z r : V}

/-- Every ancestor contributes either zero or precisely its *actual*
step. This version uses only local forest pointers and a depth bound. -/
theorem dichotomy (n : Nat) (hi : g.role i = .plus) (k : K) :
    (∀ l ∈ F.ls, F.owner l = k → ParityForest.read F n i l = 0) ∨
    ∃ w, g.role w = .plus ∧ g.block w = k ∧
      ∀ l ∈ F.ls, F.owner l = k → ParityForest.read F n i l = F.step w l := by
  induction n generalizing i with
  | zero => exact .inl (fun _ _ _ => rfl)
  | succ n ih =>
    by_cases e : g.block i = k
    · exact .inr ⟨i,hi,e,fun l _ h => by rw [ParityForest.read,if_pos (h.trans e.symm)]⟩
    have e' (l : L) (hl : F.owner l = k) : F.owner l ≠ g.block i :=
      fun t => e (t.symm.trans hl)
    cases a : F.prev (g.block i) with
    | none => exact .inl (fun l _ h => by rw [ParityForest.read,if_neg (e' l h),a])
    | some b =>
      rcases ih (F.parent i b hi a).1 with h|⟨w,hw,heq,h⟩
      · exact .inl (fun l h₁ h₂ => by rw [ParityForest.read,if_neg (e' l h₂),a]; exact h l h₁ h₂)
      · exact .inr ⟨w,hw,heq,fun l h₁ h₂ => by
          rw [ParityForest.read,if_neg (e' l h₂),a]; exact h l h₁ h₂⟩

def receives (b : Piece V u.ls) (a : V) :=
  if b.forward then a = b.stem else b.ports a

theorem entrance (unit : u.unit k = some p)
    (hr : g.role r = .plus)
    (early : u.depth (g.block r) < u.depth k)
    (openGate : p.forward = false → p.ports p.gate)
    (linked : p.h (enter p) + u.value (g.h r) = 0)
    (hi : g.role i = .plus) (recv : receives u p z)
    (tight : p.h z + u.value (g.h i) = 0) :
    i = r ∧ z = enter p := by
  have t : z = enter p := by
    cases fw : p.forward with
    | true => simpa [receives,enter,fw] using recv
    | false =>
      have hz : p.ports z := by simpa [receives,fw] using recv
      have hy := openGate fw
      simp only [enter,fw,Bool.false_eq_true,↓reduceIte] at linked ⊢
      let f := forest u
      let path := paths f
      have val : ∀ a, g.role a = .plus → code (path.coeff a) u.ls = u.value (g.h a) :=
        path.price
      have diff : code (path.coeff i) u.ls - code (path.coeff r) u.ls =
          code (p.proof.dig p.gate) u.ls - code (p.proof.dig z) u.ls := by
        rw [val i hi,val r hr,←p.proof.sum _ hy,←p.proof.sum _ hz]; omega
      have d := recover (path.bounded _ hi) (path.bounded _ hr)
        (p.proof.size _ hy) (p.proof.size _ hz) u.ls diff
      have noR (l : L) (hl : l ∈ u.ls) (ho : u.owner l = k) : path.coeff r l = 0 := by
        apply Classical.byContradiction
        intro hn
        have ne : u.owner l ≠ g.block r := by
          rw [ho]; intro e; rw [e] at early; omega
        have lt : u.depth (u.owner l) < u.depth (g.block r) := path.ancestors r hr l hl hn ne
        rw [ho] at lt; omega
      have owner (a : V) (ha : p.ports a) (l : L) (hl : l ∈ u.ls)
          (hn : p.proof.dig a l ≠ 0) : u.owner l = k :=
        u.privateLine _ p unit l hl (p.proof.support a ha l hl hn)
      rcases dichotomy f (u.depth (g.block i)+1) hi k with h|⟨w,hw,he,h⟩
      · apply p.proof.unique _ _ hz hy
        intro l hl
        by_cases ho : u.owner l = k
        · have e := d l hl
          have a : path.coeff i l = 0 := h l hl ho
          have b := noR l hl ho
          omega
        · have a : p.proof.dig z l = 0 :=
            Classical.byContradiction (fun e => ho (owner _ hz l hl e))
          have b : p.proof.dig p.gate l = 0 :=
            Classical.byContradiction (fun e => ho (owner _ hy l hl e))
          exact a.trans b.symm
      · obtain ⟨l,hl,hn⟩ := p.proof.nonzero _ hz
        have ho := owner _ hz l hl hn
        have e := d l hl
        have a : path.coeff i l = p.proof.dig p.gate l := by
          have a' : path.coeff i l = step u w l := h l hl ho
          rw [a']
          simp [step,he,unit,ParityUnits.digits,exitAt,fw]
        have b := noR l hl ho
        omega
  refine ⟨same (forest u) hi hr ?_,t⟩
  change u.value (g.h i) = u.value (g.h r)
  rw [t] at tight; omega

#print axioms same
#print axioms maximal
#print axioms sidon
#print axioms dichotomy
#print axioms entrance
end ParitySender
