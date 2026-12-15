import ForestDialMotion

/-!
Discharge the affine continuation obligations for a real post-merge
matrix. Internal slack is invariant even for the bud-tip edge and
for a positive singleton cut strictly inside a new source unit.
-/
namespace ForestLine.Post
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityPriceMotion ParityBud ParityGuard ParityClipRay ParityShieldPort
  ParityProgressWitness ParityProgressSlope ParityProgressNext
open Classical hiding choice
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {x y k : Nat} (q : Post w)
  {R : Nat → Prop} {L : List Nat}

theorem uncharged (a : q.interior x) (b : q.interior y) :
    sep q.area (ParityClipRay.rate ∘ q.turn) q.cs x y = 0 := by
  apply ParityClipRay.no_cut
  intro k m ne
  by_cases st : k ∈ q.zs
  · exact ite_eq_left st
  have live := (List.mem_append.mp m).resolve_right st
  have inSlot : slot u ∈ q.ds ++ q.us := by rw [q.starts]; exact List.mem_cons_self
  have t₁ : q.area k x = true ↔ k = slot u := by
    refine ⟨fun h => q.uniqueMoving live inSlot h (q.inSlot.mpr a),?_⟩
    rintro rfl
    exact q.inSlot.mpr a
  have t₂ : q.area k y = true ↔ k = slot u := by
    refine ⟨fun h => q.uniqueMoving live inSlot h (q.inSlot.mpr b),?_⟩
    rintro rfl
    exact q.inSlot.mpr b
  exact False.elim (ne (Bool.eq_iff_iff.mpr (t₁.trans t₂.symm)))

theorem dummyFee (np : q.parent ≠ none) :
    sep q.area (ParityClipRay.rate ∘ q.turn) q.cs (tip u) (bud u) = 1 := by
  have live : slot u ∈ q.ds ++ q.us := by rw [q.starts]; exact List.mem_cons_self
  rw [one_cut (S:=q.area) (cs:=q.cs) q.turn (List.mem_append_left _ live) q.noDup (fun _ h => q.crossTip np h)]
  rw [q.raised live]
  rfl

theorem localBalance (v : ParityPriceEvent.Valid u sc t) (run : q.Reach R L)
    (nz : q.table x y ≠ 0) (same : ¬q.between x y) :
    ParityClipRay.rate (q.vertex R L x) + ParityClipRay.rate (q.vertex R L y) =
      sep q.area (ParityClipRay.rate ∘ q.turn) q.cs x y := by
  by_cases gx : q.grouped x
  · have gy : q.grouped y :=
      Classical.byContradiction (fun n => same ⟨fun eq => n ((q.groupEq eq).mp gx),fun h => n h.2⟩)
    by_cases isBud : x = bud u ∨ y = bud u
    · obtain ⟨np,order⟩ := q.budSelf v nz gx gy isBud
      rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [q.tipVelocity np,q.budVelocity run,q.dummyFee np]; rfl
      rw [q.tipVelocity np,q.budVelocity run,ParityTight.sep_symm,q.dummyFee np]; rfl
    have a : q.interior x := by unfold grouped at gx; unfold interior; grind
    have b : q.interior y := by unfold grouped at gy; unfold interior; grind
    rw [vertex,ite_eq_left (show q.covered x from .inl a),vertex,
      ite_eq_left (show q.covered y from .inl b),q.uncharged a b]
    rfl
  have eq : x/2 = y/2 := Classical.byContradiction (fun n => same ⟨n,fun h => gx h.1⟩)
  have cut := q.outsideSelf v nz eq gx
  have hx : x/2 ∈ ids u := (List.mem_filter.mp cut).1
  have zero : sep q.area (ParityClipRay.rate ∘ q.turn) q.cs x y = 0 := by
    apply ParityClipRay.no_cut
    intro k _ ne
    exact False.elim (ne (Bool.eq_iff_iff.mpr (by
      rw [q.incidence _ hx,q.incidence _ (eq ▸ hx),eq])))
  rw [vertex,ite_eq_left (show q.covered x from .inr cut),vertex,
    ite_eq_left (show q.covered y from .inr (eq ▸ cut)),zero]
  rfl

noncomputable def ray (v : ParityPriceEvent.Valid u sc t) (ok : Prepared q)
    (run : q.Reach R L) :
    Ray (ParityCollision.lines u) t.B q.area q.pairAt q.ds q.us q.zs (q.front R L)
      q.signed (rates u z) [] (q.duty R L) q.table where
  vert := along q.signed (q.vertex R L)
  cut := along (rates u z) q.turn
  motion := fun δ _ => q.motion ok run δ
  nonneg := q.nonnegative
  positive := by simp
  prices := by
    intro δ p k _
    left
    rw [along,turn]
    split <;> simp only [move] <;> grind
  speed := by
    intro δ _ i
    change height q.area q.cs _ _ i = _
    rw [ParityClipRay.speed (q.speed run i),(q.priceIdentities i i).2]
    rfl
  contact := fun _ _ _ _ => ⟨rfl,rfl⟩
  localDF := by
    intro i j nz _
    have df := q.feasible v ok i j (.inl nz)
    rw [q.chargeEq] at df
    change sep q.area (rates u z) q.cs _ _ ≤ _
    rw [(q.priceIdentities i j).1]
    exact df
  internal := fun _ _ _ _ e h =>
    stationary (q.localBalance v run e (fun a => h (q.separate.mpr a))) _ _ _
#print axioms uncharged
#print axioms dummyFee
#print axioms localBalance

end ForestLine.Post
