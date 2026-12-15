import RebuildForced
/-! From closure and *all* point witnesses, recover the full layer and
strict positive slack on every potential inter-unit collision. -/
namespace RebuildPartition
open Lean.Grind ParityBud ParityOptimal ParityShieldTerm ParityProgressShape
  ParityConnectGate RebuildGeometry RebuildMove RebuildPrices RebuildLive RebuildLimbs
  RebuildVirtual RebuildSlack RebuildTangent RebuildForced

variable {w : World} {H i j v k : Nat} {ks cs xs : List Nat} {a σ : Nat → Int}

theorem outside (σ : Nat → Int) (off : ∀ k ∈ ks, w.S k i ≠ true) :
    depth w σ ks i = 0 := by
  apply zeroPrice
  intro k hk
  rw [ite_eq_right (off _ hk)]

theorem reach (l : Limbs w H ks) (b : Bare w ks a)
    (all : ∀ i ∈ ends w.G, w.S H i = true → 1 ≤ role w H ks a σ i) :
    Layer w H ks := by
  apply RebuildLimbs.partition l
  intro i hi inside
  obtain ⟨e,he,t⟩ := ParityTight.ends_iff.mp hi
  have same (k) (hk : k ∈ w.keys) : w.S k i = w.S k e.1 ∧ w.S k i = w.S k e.2 := by
    have h := w.real _ hk _ he
    rcases t with rfl|rfl <;> exact ⟨by grind,by grind⟩
  apply Classical.byContradiction
  intro no
  have off (k) (hk : k ∈ ks) : w.S k i ≠ true := fun s => no ⟨k,hk,s⟩
  have x : e.1 ∈ ends w.G := ParityTight.ends_iff.mpr ⟨_,he,.inl rfl⟩
  have y : e.2 ∈ ends w.G := ParityTight.ends_iff.mpr ⟨_,he,.inr rfl⟩
  have u := all _ x ((same _ l.root).1.symm.trans inside)
  have z := all _ y ((same _ l.root).2.symm.trans inside)
  rw [role,trialReal l _ _ x,outside _ (fun _ h r =>
    off _ h ((same _ (l.known h)).1.trans r))] at u
  rw [role,trialReal l _ _ y,outside _ (fun _ h r =>
    off _ h ((same _ (l.known h)).2.trans r))] at z
  have opposite := b.line _ he
  omega

theorem oneDepth (l : Limbs w H ks) (σ : Nat → Int) (hk : k ∈ ks) (m : w.S k i = true) :
    depth w σ ks i = σ k := by
  have p := List.perm_cons_erase hk
  have out := (List.nodup_cons.mp (p.nodup_iff.mp l.nd)).1
  have rest : depth w σ (ks.erase k) i = 0 := by
    apply outside
    intro j hj t
    have eq := l.disjoint _ (List.mem_of_mem_erase hj) _ hk _ t m
    exact out (eq ▸ hj)
  unfold depth
  rw [price_perm _ p]
  change (if w.S k i then σ k else 0) + depth w σ (ks.erase k) i = _
  rw [ite_eq_left m,rest]; omega

theorem childRole (l : Limbs w H ks) (b : Bare w ks a) (σ : Nat → Int)
    (hk : k ∈ ks) (hi : i ∈ w.panel) (m : w.S k i = true) :
    role w H ks a σ i = σ k := by
  rw [role,oneDepth l _ hk m,trialChild l b _ hk hi m]
  omega

theorem tipRole (l : Limbs w H ks) (b : Bare w ks a) (σ : Nat → Int) :
    role w H ks a σ (tip w H) = 1 := by
  have notBud : ∀ k ∈ ks, tip w H ≠ bud w k := fun _ h => (budNotTip l h).symm
  have notChild : ∀ k ∈ ks, w.S k (tip w H) ≠ true :=
    fun _ h e => Bool.false_ne_true ((tipOutside l h).symm.trans e)
  rw [role,outside _ notChild,trial,kidsPrice _ _ notBud]
  simp [mark,bump,b.dummy _ l.root _ (tipSlot w H)]

theorem positiveRole (l : Limbs w H ks) (b : Bare w ks a)
    (all : ∀ i ∈ ends w.G, w.S H i = true → 1 ≤ role w H ks a σ i)
    (hi : i ∈ w.panel) (p : positive w H ks i) :
    w.S H i = true ∧ 1 ≤ role w H ks a σ i := by
  by_cases e : i = tip w H
  · subst i
    rw [tipRole l b]
    exact ⟨(sides l.root).1,by omega⟩
  have existsChild : ∃ k ∈ ks, w.S k i = true := by
    apply Classical.byContradiction
    intro no
    have z : pop (belongs w i) ks = 0 :=
      (ParityTight.zero _).mpr (fun k h t => no ⟨k,h,t⟩)
    simp [positive,z,isTip,e] at p
  obtain ⟨k,hk,m⟩ := existsChild
  obtain ⟨v,hv,t⟩ := l.inhabited _ hk
  have low := (l.proper _ hk).2
  have h := all _ hv (low _ t)
  rw [childRole l b _ hk (List.mem_append_left _ hv) t] at h
  rw [childRole l b _ hk hi m]
  exact ⟨low _ m,h⟩

variable {P F : Type} [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] [Field F]
variable {s : State F P}

def Full (s : State F P) (H : Nat) :=
  ∀ i ∈ ends s.w.G, s.w.S H i = true → Waiting s H i

theorem layerAndStrict (valid : Feasible s.w s.cs s.M s.p) (pos : 0 < s.p.q H)
    (c : Closed s H ks a σ) (f : Full s H) :
    Layer s.w H ks ∧ ∀ i j, s.M i j ≠ 0 → critical s.w H ks i j →
      0 < slack s.w s.cs s.p i j := by
  have all : ∀ i ∈ ends s.w.G, s.w.S H i = true → 1 ≤ role s.w H ks a σ i :=
    fun _ m t => force valid pos c (f _ m t)
  refine ⟨reach c.limbs c.bare all,?_⟩
  rintro i j nz ⟨x,y,diff⟩
  obtain ⟨hi,hj⟩ := valid.support _ _ nz
  obtain ⟨u,h⟩ := positiveRole c.limbs c.bare all hi x
  obtain ⟨t,g⟩ := positiveRole c.limbs c.bare all hj y
  have ne : sep s.w.S s.p.q s.cs i j ≠ s.p.a i + s.p.a j := by
    intro e
    have wrong := c.noEdge _ _ nz u t e diff
    omega
  have le := valid.dual _ _ nz
  unfold slack
  grind

#print axioms outside
#print axioms reach
#print axioms oneDepth
#print axioms childRole
#print axioms tipRole
#print axioms positiveRole
#print axioms layerAndStrict

end RebuildPartition
