import ForestDialFrame

/-! The graph on the consecutive dual event. This is defined for the
formal motion; its restriction to the merged unit does not depend on
the size of a positive step. For feasible steps the corresponding
post-motion dual is constructed below. -/
namespace ForestLine.Post
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityPriceMotion ParityBud ParityBR ParityProgressWitness
  ParityGuard ParityClipRay

variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {q : Post w}


variable (q : Post w) {x y k : Nat}
  {R : Nat → Prop} {L : List Nat} {δ : Lex P}

noncomputable def nextRate (δ : Lex P) := ParityClipRay.along (rates u z) q.turn δ
noncomputable def nextSigned (R : Nat → Prop) (L : List Nat) (δ : Lex P) :=
  ParityClipRay.along q.signed (q.vertex R L) δ

noncomputable def after (R : Nat → Prop) (L : List Nat) (δ : Lex P) : Graph Nat where
  edge x y := Touch q.table x y ∧ sep q.area (q.nextRate δ) q.cs x y =
    q.nextSigned R L δ x + q.nextSigned R L δ y
  pos c := ∃ k ∈ q.cs, 0 < q.nextRate δ k ∧ c = fun i => q.area k i = true

theorem nextPositive (pos : 0 < δ) (hk : k ∈ q.cs) : 0 < q.nextRate δ k := by
  unfold nextRate ParityClipRay.along
  rcases q.every.mp hk with h|h
  · subst k
    have m : slot u ∈ q.ds ++ q.us := by rw [q.starts]; exact List.mem_cons_self
    rw [q.raised m,move,zero]
    grind
  have e : rates u z k = z.time := by rw [rates,cutId,ite_eq_right (slots _ h),rate]
  have p := w.pos
  rw [e,turn]
  split <;> rw [move] <;> grind

theorem afterPos (pos : 0 < δ) (c : Nat → Prop) :
    (q.after R L δ).pos c ↔ q.graph.pos c ∨ c = q.interior := by
  constructor
  · rintro ⟨k,hk,_,rfl⟩
    rcases q.every.mp hk with rfl|h
    · right; funext i; exact propext q.inSlot
    left
    exact ⟨k,h,w.pos,by rw [q.oldZone h]⟩
  rintro (⟨k,h,_,rfl⟩|rfl)
  · have hk := q.every.mpr (.inr h)
    exact ⟨k,hk,q.nextPositive pos hk,by rw [q.oldZone h]⟩
  have hs : slot u ∈ q.cs := q.every.mpr (.inl rfl)
  exact ⟨_,hs,q.nextPositive pos hs,by funext i; exact propext q.inSlot.symm⟩

theorem still (x : Nat) (h : q.interior x) :
    q.nextSigned R L δ x = q.signed x := by
  rw [nextSigned,ParityClipRay.along,vertex,ite_eq_left (show q.covered x from .inl h),move]

theorem sameRate (hx : q.interior x) (hy : q.interior y) :
    sep q.area (q.nextRate δ) q.cs x y = charge u t z x y := by
  have fixed : ∀ k ∈ q.cs, q.area k x ≠ q.area k y → q.turn k = .idle := by
    intro k hk neq
    rcases List.mem_append.mp hk with moving|stationary
    · have top : slot u ∈ q.ds ++ q.us := by rw [q.starts]; exact List.mem_cons_self
      have a : q.area k x = true → k = slot u :=
        fun e => q.uniqueMoving moving top e (q.inSlot.mpr hx)
      have b : q.area k y = true → k = slot u :=
        fun e => q.uniqueMoving moving top e (q.inSlot.mpr hy)
      have ne : k ≠ slot u := by
        rintro rfl
        exact neq ((q.inSlot.mpr hx).trans (q.inSlot.mpr hy).symm)
      exact False.elim (neq (by grind))
    exact ite_eq_left stationary
  rw [nextRate,sep_move,no_cut fixed,IntModule.zero_zsmul,(q.priceIdentities _ _).1]
  grind

theorem innerSame (hx : q.interior x) (hy : q.interior y) :
    (q.after R L δ).edge x y ↔ q.graph.edge x y := by
  change (Touch q.table x y ∧ sep q.area (q.nextRate δ) q.cs x y =
      q.nextSigned R L δ x + q.nextSigned R L δ y) ↔ _
  rw [q.still _ hx,q.still _ hy,q.sameRate hx hy]
  rfl

theorem newHeight (run : q.Reach R L) (hx : q.interior x) :
    height q.area q.cs (q.nextSigned R L δ) (q.nextRate δ) x = q.reduced x - δ := by
  rw [nextSigned,nextRate,ParityClipRay.speed (q.speed run x), (q.priceIdentities x x).2,
    q.plusAt.mpr (show q.positive R x from .inr hx),move]

noncomputable def afterDual (pos : 0 < δ)
    (ok : ∀ i j, q.table i j ≠ 0 → sep q.area (q.nextRate δ) q.cs i j ≤
      q.nextSigned R L δ i + q.nextSigned R L δ j) :
    ParityTight.Dual (q.after R L δ) (Touch q.table) Nat (Lex P) where
  h := q.nextSigned R L δ
  S := q.area
  q := q.nextRate δ
  cs := q.cs
  nonneg := fun _ h => by have := q.nextPositive pos h; grind
  feasible := by
    rintro i j (nz|nz)
    · exact ok _ _ nz
    rw [ParityTight.sep_symm,AddCommMonoid.add_comm]
    exact ok _ _ nz
  edge := fun _ _ => Iff.rfl
  pos := fun _ => Iff.rfl

#print axioms nextPositive
#print axioms afterPos
#print axioms still
#print axioms sameRate
#print axioms innerSame
#print axioms newHeight
end ForestLine.Post
