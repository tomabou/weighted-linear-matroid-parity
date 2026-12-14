import ParityRound
import ParityLayout

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A slot holds a bud and tip, initially in either order. Read its orientation
from the exchange rectangle. Prove the geometric conditions and the repair order
directly on the laminar family, including arbitrary reserved labels. -/
namespace ParityConnectGate
open Lean.Grind ParityPeelPass ParityGateGeo ParityFixDual ParityBud ParityGateSum

variable {V K P : Type} {S : K → V → Bool} {cs old new : List K} {g : K → Gate V}
  {X Y : List V} {i j k : K}

def swapGate (p : Gate V) : Gate V :=
  ⟨p.col, p.row, !p.tipRow, fun x => !p.mark x, by simp [p.mc], by simp [p.mr]⟩

def turn (X Y : List V) (p : Gate V) : Gate V :=
  if (Y.filter p.mark).length < (X.filter p.mark).length then p else swapGate p

theorem popLength (s : V → Bool) (A : List V) : pop s A = (A.filter s).length := by
  induction A with
  | nil => rfl
  | cons v vs ih => cases e : s v <;> simp [pop, e, ih, Nat.add_comm]

theorem oddTurn (p : Gate V) (s : V → Bool)
    (insideEq : ∀ x, inside p x ↔ s x = true)
    (size : X.length = Y.length) (odd : pop s (X++Y) % 2 = 1) :
    ParitySelect.bias X Y (turn X Y p) := by
  have cnt (A : List V) :
      (A.filter p.mark).length + (A.filter (fun x => !p.mark x)).length = A.length := by
    simpa only [List.length_append] using (ParityLayout.filter_split A p.mark).length_eq.symm
  have c := cnt X
  have d := cnt Y
  have r : s = if p.tipRow then p.mark else (fun i => !p.mark i) := by
    funext x
    have e := insideEq x
    unfold inside at e
    cases hx : p.tipRow <;> cases hy : p.mark x <;> simp [hx,hy] at * <;> grind
  rw [ParityOptimal.pop_append, popLength, popLength, r] at odd
  unfold turn
  split
  · assumption
  · change (Y.filter (fun x => !p.mark x)).length < (X.filter (fun x => !p.mark x)).length
    split at odd <;> omega

def Below (S : K → V → Bool) (i j : K) := ∀ x, S i x = true → S j x = true
def Laminar (S : K → V → Bool) (cs : List K) :=
  ∀ i ∈ cs, ∀ j ∈ cs, Below S i j ∨ Below S j i ∨ ∀ x, S i x = true → S j x = false

/-- At a slot, exactly its own cut separates the two dummy names. -/
structure Ports (S : K → V → Bool) (cs : List K) (g : K → Gate V) (i : K) : Prop where
  mem : i ∈ cs
  same : ∀ x, inside (g i) x ↔ S i x = true
  other : ∀ k ∈ cs, k ≠ i → S k (g i).row = S k (g i).col

theorem side (a : Ports S cs g i) :
    S i (g i).row = (g i).tipRow ∧ S i (g i).col = !(g i).tipRow := by
  have p := a.same (g i).row
  have q := a.same (g i).col
  unfold inside at p q
  rw [(g i).mr] at p
  rw [(g i).mc] at q
  cases h : (g i).tipRow <;> simp [h] at * <;> grind

theorem splitKey (a : Ports S cs g i) (hc : k ∈ cs) :
    S k (g i).row ≠ S k (g i).col ↔ k = i := by
  constructor
  · intro h
    exact Classical.byContradiction fun he => h (a.other _ hc he)
  · rintro rfl
    rw [(side a).1,(side a).2]; simp

theorem shape (a : Ports S cs g i) : Shape S cs (g i) := by
  intro k hk ne x
  have e := (splitKey a hk).mp ne
  subst k
  rw [(side a).1]
  have h := a.same x
  unfold inside at h
  cases e : (g i).tipRow <;> simp [e] at * <;> grind

theorem geom (lam : Laminar S cs) (a : Ports S cs g i) :
    Geometry S cs (g i) := by
  intro k hk
  have base : (∀ x y, S i x = true → S i y = true → S k x = S k y) ∨
      (∀ x y, S i x = false → S i y = false → S k x = S k y) := by
    rcases lam _ a.mem _ hk with h | h | h
    · exact .inl fun x y e f => (h x e).trans (h y f).symm
    · right
      intro x y e f
      have r := h x
      have s := h y
      grind
    · exact .inl fun x y e f => (h x e).trans (h y f).symm
  have row (x) (hx : (g i).mark x = true) : S i x = S i (g i).row :=
    (shape a _ a.mem ((splitKey a a.mem).mpr rfl) x).mpr hx
  have col (x) (hx : (g i).mark x = false) : S i x = S i (g i).col := by
    have := shape a _ a.mem ((splitKey a a.mem).mpr rfl) x
    have := (splitKey a a.mem).mpr rfl
    cases e : S i (g i).row <;> grind
  rcases base with h|h
  · cases e : (g i).tipRow
    · right
      have v := (side a).2.trans (show (!(g i).tipRow) = true by simp [e])
      exact fun x hx => h _ _ ((col _ hx).trans v) v
    · left
      have v := (side a).1.trans e
      exact fun x hx => h _ _ ((row _ hx).trans v) v
  · cases e : (g i).tipRow
    · left
      have v := (side a).1.trans e
      exact fun x hx => h _ _ ((row _ hx).trans v) v
    · right
      have v := (side a).2.trans (show (!(g i).tipRow) = false by simp [e])
      exact fun x hx => h _ _ ((col _ hx).trans v) v

theorem laterOutside (lam : Laminar S cs) (a : Ports S cs g i) (b : Ports S cs g j)
    (ord : ¬Below S j i) : ¬inside (g i) (g j).row ∧ ¬inside (g i) (g j).col := by
  have ne : i ≠ j := fun e => ord (by subst j; exact fun _ h => h)
  have eq := b.other _ a.mem ne
  have u := (splitKey b b.mem).mpr rfl
  rw [a.same, a.same]
  rcases lam _ a.mem _ b.mem with h|h|h
  · have r := h (g j).row
    have s := h (g j).col
    grind
  · exact False.elim (ord h)
  · have r := h (g j).row
    have s := h (g j).col
    grind

theorem earlier (lam : Laminar S cs) (a : Ports S cs g i) (b : Ports S cs g j)
    (ord : ¬Below S j i) (nr : (g j).row ≠ (g i).row) (nc : (g j).col ≠ (g i).col) :
    Before (g i) (g j) := by
  have ne : j ≠ i := fun e => ord (by subst j; exact fun _ h => h)
  have eq := a.other _ b.mem ne
  obtain ⟨r,c⟩ := laterOutside lam a b ord
  refine ⟨nr,nc,r,c,?_⟩
  have stable : ∀ x, inside (g i) x → S j x = S j (g i).row := by
    have hit : inside (g i) (g i).row ∨ inside (g i) (g i).col := by
      unfold inside
      rw [(g i).mr, (g i).mc]
      cases (g i).tipRow <;> simp
    intro x hx
    have m := (a.same x).mp hx
    rcases lam _ a.mem _ b.mem with h|h|h
    · rcases hit with t|t
      · exact (h _ m).trans (h _ ((a.same _).mp t)).symm
      · exact (h _ m).trans ((h _ ((a.same _).mp t)).symm.trans eq.symm)
    · exact False.elim (ord h)
    · rcases hit with t|t
      · exact (h _ m).trans (h _ ((a.same _).mp t)).symm
      · exact (h _ m).trans ((h _ ((a.same _).mp t)).symm.trans eq.symm)
  have same (x) (hx : hull (g i) x) : S j x = S j (g i).row := by
    rcases hx with h|rfl|rfl
    · exact stable _ h
    · rfl
    · exact eq.symm
  intro x y hx hy
  have q := (same _ hx).trans (same _ hy).symm
  have e := shape b _ b.mem ((splitKey b b.mem).mpr rfl)
  have rx := e x
  have ry := e y
  grind

#print axioms popLength
#print axioms oddTurn
#print axioms side
#print axioms splitKey
#print axioms shape
#print axioms geom
#print axioms laterOutside
#print axioms earlier
end ParityConnectGate
