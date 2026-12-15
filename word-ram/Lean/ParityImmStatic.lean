import ParityImmBuild

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Static cut incidence and DF3 after an immediate double contact.
The new cut agrees with the old pair-index predicate on every
original endpoint. Only the two dummy endpoints need special care. -/
namespace ImmStatic
open Lean.Grind ParityCode ParityPrice ParityGrowthSolve ParityPricePlain
  ParityPriceMotion ParityBud ParityCollision ParityDefect ParityLayout
  ImmReady ImmBuild
variable {F P : Type} (u : Input F P) [Field F] [DecidableEq F]
  [IntModule P] [LE P] {t : ParityInit.Table Nat F} {z : Result P} {r g a : Nat}
  (b : Ready u t z r g a)

include b

theorem incidence (k i : Nat) (m : i ∈ ends (lines u)) :
    ImmDual.sets S (T u) g a k i = S k i := by
  unfold ImmDual.sets
  split
  next e =>
    subst k
    have ne : i ≠ T u := fun h => fresh u _ (.inl h) m
    have ga := b.data.ga
    have both := b.data.together
    have s : i = T u ∨ i = g ∨ i = a ↔ i/2 = g/2 := by omega
    simp only [ImmDual.inside,S,s]
  rfl

theorem real : ∀ k ∈ [g/2] ++ cuts u t, ∀ e ∈ lines u,
    ImmDual.sets S (T u) g a k e.1 = ImmDual.sets S (T u) g a k e.2 := by
  intro k _ e he
  rw [incidence u b _ _ (ParityTight.ends_iff.mpr ⟨e,he,.inl rfl⟩),
      incidence u b _ _ (ParityTight.ends_iff.mpr ⟨e,he,.inr rfl⟩),
      S,S,ParityPriceMotion.real u he]

theorem outside : ∀ k ∈ cuts u t, k ∉ [g/2] := by
  intro k m h
  have bad := b.off k m g (by simp)
  simp [S,List.mem_singleton.mp h] at bad

theorem bare : ∀ d ∈ [D u], ∀ k ∈ g/2 :: cuts u t,
    ImmDual.sets S (T u) g a k d = false := by
  intro d md k mk
  obtain rfl := List.mem_singleton.mp md
  rcases List.mem_cons.mp mk with eq|hk
  · have nd := b.nd
    simp [ImmDual.sets,eq,ImmDual.inside] at nd ⊢
    grind
  · have ne : k ≠ g/2 := fun e => outside u b k hk (List.mem_singleton.mpr e)
    rw [ImmDual.sets,if_neg ne]
    exact b.off k hk _ (by simp)

theorem tip : ∀ k ∈ g/2 :: cuts u t,
    (ImmDual.sets S (T u) g a k (T u) = true ↔ k = g/2) := by
  intro k mk
  rcases List.mem_cons.mp mk with eq|hk
  · simp [ImmDual.sets,eq,ImmDual.inside]
  · have ne : k ≠ g/2 := fun e => outside u b k hk (List.mem_singleton.mpr e)
    rw [ImmDual.sets,if_neg ne,b.off k hk _ (by simp)]
    simp [ne]

theorem dummy : ∀ k ∈ [g/2] ++ cuts u t, ∀ j ∈ [g/2],
    (ImmDual.sets S (T u) g a k (row u t r) ≠
      ImmDual.sets S (T u) g a k (col u t r) ↔ k = j) := by
  intro k hk j hj
  obtain rfl := List.mem_singleton.mp hj
  have bd := bare u b _ List.mem_cons_self k hk
  have tp := tip u b k hk
  unfold row col
  split <;> rw [bd] <;> grind

theorem normal : ∀ k ∈ [g/2], ∀ e ∈ lines u, single t.B e = true →
    ImmDual.sets S (T u) g a k e.1 = false := by
  intro k hk e he h
  obtain rfl := List.mem_singleton.mp hk
  rw [incidence u b _ _ (ParityTight.ends_iff.mpr ⟨e,he,.inl rfl⟩),S,decide_eq_false_iff_not]
  intro eq
  have bad : single t.B (pair (g/2)) = false := b.data.normal
  rw [←eq,(circ u he).1,h] at bad
  contradiction

theorem sparse : ∀ k ∈ cuts u t, ((lines u).filter
    (fun e => single t.B e && ImmDual.sets S (T u) g a k e.1)).length ≤ 1 := by
  intro k _
  have same : (lines u).filter (fun e => single t.B e && ImmDual.sets S (T u) g a k e.1) =
      (lines u).filter (fun e => single t.B e && S k e.1) := by
    apply List.filter_congr
    intro e he
    rw [incidence u b _ _ (ParityTight.ends_iff.mpr ⟨e,he,.inl rfl⟩)]
  rw [same]
  exact ParityPriceMotion.sparse u t.B k

theorem separate : ∀ e ∈ lines u, single t.B e = true →
    ((cuts u t).filter (fun k => ImmDual.sets S (T u) g a k e.1)).length ≤ 1 := by
  intro e he _
  simp only [incidence u b _ e.1 (ParityTight.ends_iff.mpr ⟨e,he,.inl rfl⟩)]
  exact ParityPriceMotion.separate (cuts u t) (nodup u t) e.1

theorem df3 : ∀ k ∈ [g/2],
    ImmDual.height (physical u t z.h z.time) (T u) (D u) g (row u t r) +
    ImmDual.height (physical u t z.h z.time) (T u) (D u) g (col u t r) =
    ImmDual.prices (fun _ => z.time) g k := by
  intro k hk
  obtain rfl := List.mem_singleton.mp hk
  have ne : D u ≠ T u := fun e => (List.nodup_cons.mp b.nd).1 (List.mem_cons.mpr (.inl e))
  unfold row col
  split <;> simp only [ImmDual.height,ImmDual.prices,ne,↓reduceIte] <;> grind

theorem donor : ∀ d ∈ [D u],
    d ∈ dr ([g/2].map (fun _ => (row u t r,col u t r))) ∨
    d ∈ dc ([g/2].map (fun _ => (row u t r,col u t r))) := by
  intro d hd
  obtain rfl := List.mem_singleton.mp hd
  simp only [dr,dc,List.map_cons,List.map_nil,List.mem_singleton,row,col]
  rcases b.orient with p | p
  · exact .inr (if_pos p.row).symm
  split <;> simp

#print axioms incidence
#print axioms real
#print axioms outside
#print axioms bare
#print axioms tip
#print axioms dummy
#print axioms normal
#print axioms sparse
#print axioms separate
#print axioms df3
#print axioms donor
end ImmStatic
