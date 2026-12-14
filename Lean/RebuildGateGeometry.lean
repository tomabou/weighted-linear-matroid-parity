import RebuildChildren
import RebuildRetire
/-! A uniform BT2 transport rule. An axis of gate J can meet an
opposite-side axis only if that axis is its own mate. Impulses describe
all entries changed by a border, a Graft, or Schur deletion of gate k.
They are allowed in either orientation. -/
namespace RebuildGateGeometry
open Lean.Grind ParityBud ParityConnectGate RebuildGeometry RebuildMove
  RebuildPrices RebuildLive RebuildLimbs RebuildChildren RebuildBorderShape
  RebuildRetire

variable {F P : Type} {w : World} {k J i x y u v : Nat}
def Side (w : World) (k : Nat) (b : Bool) (x : Nat) := w.S k x = b ∨ slot w k x

theorem notOwn (hk : k ∈ w.keys) (hj : J ∈ w.keys) (ne : J ≠ k)
    (a : slot w J x) : ¬slot w k x :=
  fun b => ne (owner hj hk a b)

theorem disjointAxis (hk : k ∈ w.keys) (hj : J ∈ w.keys) (ne : J ≠ k)
    {b : Bool} (sx : slot w J x) (a : Side w k b x) (d : Side w k (!b) y) :
    ¬slot w J y := by
  intro sy
  have one := a.resolve_right (notOwn hk hj ne sx)
  have two := d.resolve_right (notOwn hk hj ne sy)
  have eq := sameSide hk hj ne.symm sx sy
  cases b <;> grind

theorem constant (lam : Laminar w.S w.keys) (hk : k ∈ w.keys) (hj : J ∈ w.keys)
    (ne : J ≠ k) {b : Bool} (sx : slot w J x) (a : Side w k b x)
    (d : Side w k (!b) y) (e : Side w k (!b) v) : w.S J y = w.S J v := by
  have m := a.resolve_right (notOwn hk hj ne sx)
  have cls (q) (h : Side w k (!b) q) (z : Nat) (zs : slot w k z) (side : w.S k z = !b)
      (same : ∀ p, w.S k p = !b → w.S J p = w.S J z) : w.S J q = w.S J z := by
    rcases h with off|atSlot
    · exact same _ off
    exact sameSide hj hk ne atSlot zs
  cases b with
  | true =>
    have low : Below w.S J k := by
      rcases lam _ hj _ hk with low|high|apart
      · exact low
      · exact False.elim (Bool.false_ne_true ((ancestorNot hj hk ne high sx).symm.trans m))
      have eq := sameSide hk hj ne.symm sx (tipSlot w J)
      exact False.elim (Bool.false_ne_true
        ((apart _ (sides hj).1).symm.trans (eq.symm.trans m)))
    have same (p) (r : w.S k p = !true) : w.S J p = w.S J (bud w k) := by
      have out : w.S J p ≠ true := fun t => Bool.false_ne_true (r.symm.trans (low _ t))
      have off : w.S J (bud w k) ≠ true := fun t =>
        Bool.false_ne_true ((sides hk).2.symm.trans (low _ t))
      grind
    exact (cls _ d _ (budSlot w k) (sides hk).2 same).trans
      (cls _ e _ (budSlot w k) (sides hk).2 same).symm
  | false =>
    have same (p) (r : w.S k p = !false) : w.S J p = w.S J (tip w k) := by
      rcases lam _ hk _ hj with low|high|apart
      · exact (low _ r).trans (low _ (sides hk).1).symm
      · exact False.elim (Bool.false_ne_true (m.symm.trans (slotInside hj hk ne high sx)))
      exact (apart _ r).trans (apart _ (sides hk).1).symm
    exact (cls _ d _ (tipSlot w k) (sides hk).1 same).trans
      (cls _ e _ (tipSlot w k) (sides hk).1 same).symm

variable [Field F] {M N : Nat → Nat → F}

def Touch (M : Nat → Nat → F) (i j : Nat) := M i j ≠ 0 ∨ M j i ≠ 0

def GateRule (w : World) (M : Nat → Nat → F) (J : Nat) :=
  M (w.t J).1 (w.t J).2 ≠ 0 ∧
  ∀ i j, Touch M i j → slot w J i → w.S J i = w.S J j ∨ slot w J j

def Guards (s : State F P) := ∀ J ∈ s.w.keys, GateRule s.w s.M J

def Impulse (w : World) (k : Nat) (M : Nat → Nat → F) (x y : Nat) :=
  Side w k false x ∧ Side w k true y ∧
    (slot w k x ∨ ∃ v, Side w k true v ∧ Touch M x v) ∧
    (slot w k y ∨ ∃ u, Side w k false u ∧ Touch M y u)

theorem exclude (hk : k ∈ w.keys) (hj : J ∈ w.keys) (ne : J ≠ k)
    (sx : slot w J x) (sy : slot w J y) : ¬ Impulse w k M x y :=
  fun q => disjointAxis hk hj ne sx q.1 q.2.1 sy

theorem oldRule (lam : Laminar w.S w.keys) (hk : k ∈ w.keys) (hj : J ∈ w.keys)
    (ne : J ≠ k) (guard : GateRule w M J) (a : Impulse w k M x y) :
    (slot w J x → w.S J x = w.S J y) ∧ (slot w J y → w.S J y = w.S J x) := by
  obtain ⟨left,right,u',v'⟩ := a
  constructor
  · intro sx
    obtain ⟨v,t,edge⟩ := u'.resolve_left (notOwn hk hj ne sx)
    have eq := (guard.2 _ _ edge sx).resolve_right (disjointAxis hk hj ne sx left t)
    exact eq.trans (constant lam hk hj ne sx left t right)
  intro sy
  obtain ⟨u,t,edge⟩ := v'.resolve_left (notOwn hk hj ne sy)
  have eq := (guard.2 _ _ edge sy).resolve_right (disjointAxis hk hj ne sy right t)
  exact eq.trans (constant lam hk hj ne sy right t left)

theorem transfer (lam : Laminar w.S w.keys) (hk : k ∈ w.keys) (hj : J ∈ w.keys)
    (ne : J ≠ k) (guard : GateRule w M J) (domain : Nat → Prop)
    (slots : ∀ i, slot w J i → domain i)
    (support : ∀ i j, N i j ≠ 0 → domain i ∧ domain j)
    (change : ∀ i j, domain i → domain j → N i j ≠ M i j →
      Impulse w k M i j ∨ Impulse w k M j i) : GateRule w N J := by
  have keep (i j) (a : slot w J i) (b : slot w J j) : N i j = M i j := by
    apply Classical.byContradiction
    intro diff
    rcases change i j (slots _ a) (slots _ b) diff with f|f
    · exact exclude hk hj ne a b f
    exact exclude hk hj ne b a f
  refine ⟨?_,?_⟩
  · rw [keep _ _ (.inl rfl) (.inr rfl)]; exact guard.1
  intro i j e si
  rcases e with e|e
  · by_cases same : N i j = M i j
    · exact guard.2 _ _ (.inl (same ▸ e)) si
    obtain ⟨a,b⟩ := support _ _ e
    rcases change _ _ a b same with f|f
    · exact .inl ((oldRule lam hk hj ne guard f).1 si)
    exact .inl ((oldRule lam hk hj ne guard f).2 si)
  by_cases same : N j i = M j i
  · exact guard.2 _ _ (.inr (same ▸ e)) si
  obtain ⟨a,b⟩ := support _ _ e
  rcases change _ _ a b same with f|f
  · exact .inl ((oldRule lam hk hj ne guard f).2 si)
  exact .inl ((oldRule lam hk hj ne guard f).1 si)

variable {s : State F P}
theorem guarded (hk : k ∈ s.w.keys) (v : Guards s) : Seal s k := by
  have own := (s.w.own _ hk _ hk).mpr rfl
  obtain ⟨nz,h⟩ := v _ hk
  refine ⟨nz,?_⟩
  cases e : s.w.S k (s.w.t k).1
  · have a : s.w.S k (s.w.t k).2 = true := by grind
    left
    intro i _ off out
    apply Classical.byContradiction
    intro edge
    have eq := h _ _ (.inr edge) (.inr rfl)
    unfold R at off
    unfold slot C at eq
    grind
  right
  intro j _ off out
  apply Classical.byContradiction
  intro edge
  have eq := h _ _ (.inl edge) (.inl rfl)
  unfold C at off
  unfold slot R at eq
  grind

#print axioms notOwn
#print axioms disjointAxis
#print axioms constant
#print axioms exclude
#print axioms oldRule
#print axioms transfer
#print axioms guarded

end RebuildGateGeometry
