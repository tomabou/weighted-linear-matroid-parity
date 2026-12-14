import RebuildTangent
/-! The immediate children of a local parent, before knowing whether
any bare lines remain. The partition after search is *not* an input. -/
namespace RebuildLimbs
open Lean.Grind ParityBud ParityOptimal ParityShieldTerm ParityProgressShape
  ParityConnectGate RebuildGeometry RebuildMove RebuildPrices RebuildLive

structure Limbs (w : World) (H : Nat) (ks : List Nat) : Prop where
  root : H ∈ w.keys
  known : ks ⊆ w.keys
  proper : ∀ k ∈ ks, k ≠ H ∧ Below w.S k H
  nd : ks.Nodup
  disjoint : ∀ k ∈ ks, ∀ l ∈ ks, ∀ i, w.S k i = true → w.S l i = true → k = l
  shadow : ∀ j ∈ w.keys, j ≠ H → Below w.S j H → ∃ k ∈ ks, Below w.S j k
  lam : Laminar w.S w.keys
  inhabited : ∀ k ∈ ks, ∃ i ∈ ends w.G, w.S k i = true

variable {w : World} {H i k j : Nat} {ks : List Nat}

theorem splitSlot (_hk : k ∈ w.keys) (s : slot w k i) :
    (i = tip w k ∨ i = bud w k) := by
  unfold tip bud
  split
  · exact s
  · exact Or.symm s

theorem sameSide (hk : k ∈ w.keys) (hj : j ∈ w.keys) (ne : k ≠ j)
    {x y : Nat} (a : slot w j x) (b : slot w j y) : w.S k x = w.S k y := by
  have eq : w.S k (w.t j).1 = w.S k (w.t j).2 :=
    Classical.byContradiction (fun e => ne ((w.own k hk j hj).mp e))
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> grind

theorem tipOutside (l : Limbs w H ks) (hk : k ∈ ks) : w.S k (tip w H) = false := by
  obtain ⟨ne,low⟩ := l.proper _ hk
  have eq := sameSide (l.known hk) l.root ne (tipSlot w H) (budSlot w H)
  have out := (sides l.root).2
  cases h : w.S k (tip w H)
  · rfl
  have t := low _ (eq.symm.trans h)
  exact t.symm.trans out

theorem budOutside (l : Limbs w H ks) (hk : k ∈ ks) (hj : j ∈ ks) :
    w.S k (bud w j) = false := by
  by_cases e : k = j
  · subst j; exact (sides (l.known hk)).2
  have eq := sameSide (l.known hk) (l.known hj) e (budSlot w j) (tipSlot w j)
  cases h : w.S k (bud w j)
  · rfl
  exact False.elim (e (l.disjoint _ hk _ hj _ (eq.symm.trans h) (sides (l.known hj)).1))

theorem ancestorNot (hj : j ∈ w.keys) (hh : H ∈ w.keys)
    (ne : j ≠ H) (low : Below w.S H j) (s : slot w j i) : w.S H i = false := by
  have eq := sameSide hh hj ne.symm s (budSlot w j)
  cases h : w.S H i
  · rfl
  exact False.elim (Bool.false_ne_true ((sides hj).2.symm.trans (low _ (eq.symm.trans h))))

theorem dummyCover (l : Limbs w H ks) (hj : j ∈ w.keys)
    (s : slot w j i) (inside : w.S H i = true) :
    i = tip w H ∨ (∃ k ∈ ks, i = bud w k) ∨ ∃ k ∈ ks, w.S k i = true := by
  by_cases h : j = H
  · subst j
    rcases splitSlot l.root s with t|rfl
    · exact .inl t
    exact False.elim (Bool.false_ne_true ((sides l.root).2.symm.trans inside))
  have lower : Below w.S j H := by
    rcases l.lam j hj H l.root with low|high|apart
    · exact low
    · exact False.elim (Bool.false_ne_true ((ancestorNot hj l.root h high s).symm.trans inside))
    have eq := sameSide l.root hj (Ne.symm h) s (tipSlot w j)
    exact False.elim (Bool.false_ne_true
      ((apart _ (sides hj).1).symm.trans (eq.symm.trans inside)))
  obtain ⟨k,hk,below⟩ := l.shadow _ hj h lower
  by_cases e : j = k
  · subst j
    rcases splitSlot hj s with rfl|rfl
    · exact .inr (.inr ⟨k,hk,(sides hj).1⟩)
    exact .inr (.inl ⟨k,hk,rfl⟩)
  exact .inr (.inr ⟨k,hk,slotInside hj (l.known hk) e below s⟩)

theorem countOne {p : Nat → Bool} (nd : ks.Nodup) (hk : k ∈ ks) (pk : p k = true)
    (one : ∀ j ∈ ks, p j = true → j = k) : pop p ks = 1 := by
  have perm := List.perm_cons_erase hk
  have out := (List.nodup_cons.mp (perm.nodup_iff.mp nd)).1
  have zero : pop p (ks.erase k) = 0 := by
    apply (ParityTight.zero p).mpr
    intro j hj e
    have t := one j (List.mem_of_mem_erase hj) e
    exact out (t ▸ hj)
  rw [pop_perm _ perm,pop,pk,zero]
  rfl

theorem childCount (l : Limbs w H ks) (hk : k ∈ ks) (m : w.S k i = true) :
    pop (belongs w i) ks = 1 :=
  countOne l.nd hk m (fun _ hj h => l.disjoint _ hj _ hk _ h m)

theorem budCount (l : Limbs w H ks) (hk : k ∈ ks) : pop (isBud w (bud w k)) ks = 1 := by
  apply countOne l.nd hk (by simp [isBud])
  intro j hj same
  have e : bud w k = bud w j := of_decide_eq_true same
  exact owner (l.known hj) (l.known hk) (e.symm ▸ budSlot w j) (budSlot w k)

theorem budNotTip (l : Limbs w H ks) (hk : k ∈ ks) : bud w k ≠ tip w H := by
  intro e
  exact (l.proper k hk).1 (owner (l.known hk) l.root
    (show slot w k (tip w H) from e ▸ budSlot w k) (tipSlot w H))

theorem noSlots (l : Limbs w H ks) (hk : k ∈ ks) (m : w.S k i = true) :
    i ≠ tip w H ∧ ∀ j ∈ ks, i ≠ bud w j := by
  constructor
  · rintro rfl
    exact Bool.false_ne_true ((tipOutside l hk).symm.trans m)
  · rintro j hj rfl
    exact Bool.false_ne_true ((budOutside l hk hj).symm.trans m)

theorem partition (l : Limbs w H ks)
    (real : ∀ i ∈ ends w.G, w.S H i = true → ∃ k ∈ ks, w.S k i = true) :
    Layer w H ks := by
  refine ⟨l.root,l.known,l.proper,l.nd,?_⟩
  intro i hi
  cases inside : w.S H i
  · have none : pop (belongs w i) ks = 0 := by
      apply (ParityTight.zero _).mpr
      exact fun k hk h => Bool.false_ne_true (inside.symm.trans ((l.proper _ hk).2 _ h))
    have noBud : pop (isBud w i) ks = 0 := by
      apply (ParityTight.zero _).mpr
      intro k hk h
      obtain ⟨n,low⟩ := l.proper _ hk
      have slot : slot w k i := (of_decide_eq_true h : i = bud w k).symm ▸ budSlot w k
      exact Bool.false_ne_true (inside.symm.trans (slotInside (l.known hk) l.root n low slot))
    have noTip : i ≠ tip w H := by
      rintro rfl
      exact Bool.false_ne_true (inside.symm.trans (sides l.root).1)
    simp [none,noBud,isTip,noTip]
  have cover : i = tip w H ∨ (∃ k ∈ ks, i = bud w k) ∨ ∃ k ∈ ks, w.S k i = true := by
    rcases List.mem_append.mp hi with r|d
    · exact .inr (.inr (real _ r inside))
    obtain ⟨t,ht,s⟩ := ParityTight.ends_iff.mp d
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
    exact dummyCover l hj s inside
  rcases cover with rfl|⟨k,hk,rfl⟩|⟨k,hk,m⟩
  · have a : pop (belongs w (tip w H)) ks = 0 := by
      apply (ParityTight.zero _).mpr
      exact fun _ h e => Bool.false_ne_true ((tipOutside l h).symm.trans e)
    have b : pop (isBud w (tip w H)) ks = 0 := by
      apply (ParityTight.zero _).mpr
      exact fun _ h e => budNotTip l h (_root_.of_decide_eq_true e).symm
    simp [a,b,isTip]
  · have a : pop (belongs w (bud w k)) ks = 0 := by
      apply (ParityTight.zero _).mpr
      exact fun _ h e => Bool.false_ne_true ((budOutside l h hk).symm.trans e)
    simp [a,budCount l hk,isTip,budNotTip l hk]
  obtain ⟨t,b⟩ := noSlots l hk m
  have a : pop (isBud w i) ks = 0 := by
    apply (ParityTight.zero _).mpr
    exact fun _ h e => b _ h (of_decide_eq_true e)
  simp [a,childCount l hk m,isTip,t]

#print axioms splitSlot
#print axioms sameSide
#print axioms tipOutside
#print axioms budOutside
#print axioms ancestorNot
#print axioms dummyCover
#print axioms countOne
#print axioms childCount
#print axioms budCount
#print axioms budNotTip
#print axioms noSlots
#print axioms partition

end RebuildLimbs
