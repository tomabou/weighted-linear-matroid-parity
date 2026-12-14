import ParityProgressSlope

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! For a representation of *any* intermediate basis with a split pair, a
paired alternative bounds the step. The representation itself can vary
with the proposed step, as during pre-projection. -/
namespace ParityProgress
open Lean.Grind ParityLayout ParityBridge ParityTerminal ParityRank ParityBud
  ParityOptimal ParityShieldTerm ParityDefect ParityProgressShape ParityProgressSlope
variable {V R F P K : Type} [DecidableEq V] [Field F] [IntModule P]
  [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {A : R → V → F} {rs : List R} {G U : Pairs V} {B N : List V}
  {M L : V → V → F} {S : K → V → Bool} {ds us zs : List K} {t : K → V × V}
  {a a' : V → P} {q q' : K → P} {δ : P}

omit [Field F] [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem exact_slope {f : V → Bool} (closed : ∀ e ∈ G, f e.1 = f e.2)
    (z : Motion G B S ds us zs t a a' q q' δ) :
    let vs := panel G (ds.map t) (xorReal B f)
    gap S (ds++us++zs) a' q' vs + copies δ (defect B G) =
      gap S (ds++us++zs) a q vs := by
  intro vs
  have eq : G.filter (one (xorReal B f)) = G.filter (single B) :=
    List.filter_congr (fun e h => xor_single _ e (closed e h))
  unfold defect
  rw [←eq]
  apply slope z
  · intro e h l
    rwa [←xor_single _ e (closed e h)]
  intro e h x y
  rw [←xor_single _ e (closed e h),one,x,y]
  rfl

theorem cap {f : V → Bool} (part : (ends G).Perm (B++N))
    (nd : (B++N++ends (ds.map t)).Nodup) (old : Basis A rs B)
    (alt : Basis A rs ((ends G).filter f)) (closed : ∀ e ∈ G, f e.1 = f e.2)
    (rep : Represents A rs B N (dr (ds.map t)) (dc (ds.map t)) M L)
    (z : Motion G B S ds us zs t a a' q q' δ)
    (nn : ∀ k ∈ ds++us++zs, 0 ≤ q' k)
    (df : ∀ i j, M i j ≠ 0 → sep S q' (ds++us++zs) i j ≤ a' i + a' j) :
    copies δ (defect B G) ≤
      gap S (ds++us++zs) a q (panel G (ds.map t) (xorReal B f)) := by
  obtain ⟨xs,ys,o,h⟩ := exchange _ part nd old alt rep
  have lo := bound o h nn df
  have eq := exact_slope closed z
  grind

/-- No Archimedean assumption. The upper bound is chosen before the
corrected fundamental matrix, updated prices or step length. -/
theorem finite (S : K → V → Bool) (us zs : List K) (a : V → P) (q : K → P)
    (part : (ends G).Perm (B++N))
    (nd : (B++N++ends (ds.map t)).Nodup)
    (old : Basis A rs B) (pos : 0 < defect B G)
    (use : V × V → Bool) (alt : Basis A rs (ends (G.filter use))) :
    ∃ limit : P, ∀ (δ : P) (a' : V → P) (q' : K → P) (M L : V → V → F),
      0 ≤ δ → Represents A rs B N (dr (ds.map t)) (dc (ds.map t)) M L →
      Motion G B S ds us zs t a a' q q' δ →
      (∀ k ∈ ds++us++zs, 0 ≤ q' k) →
      (∀ i j, M i j ≠ 0 → sep S q' (ds++us++zs) i j ≤ a' i + a' j) →
      δ ≤ limit := by
  obtain ⟨f,eq,closed⟩ := selected G use (part.nodup_iff.mpr (List.nodup_append.mp nd).1)
  rw [←eq] at alt
  refine ⟨gap S (ds++us++zs) a q (panel G (ds.map t) (xorReal B f)),?_⟩
  intro δ a' q' M L hδ rep z nn df
  have v := cap part nd old alt closed rep z nn df
  cases e : defect B G with
  | zero => omega
  | succ n =>
    rw [e,copies] at v
    have nn' := copies_nonneg hδ n
    grind

/-- The padded construction discharges the alternative selector using
just the pair basis of auxiliary columns. -/
theorem blocked (S : K → V → Bool) (us zs : List K) (a : V → P) (q : K → P)
    (part : (ends (G++U)).Perm (B++N))
    (nd : (B++N++ends (ds.map t)).Nodup)
    (old : Basis A rs B) (pos : 0 < defect B (G++U))
    (sepU : ∀ e ∈ G, e ∉ U) (alt : Basis A rs (ends U))
    (eps : P) (he : 0 < eps) :
    ∃ δ : P, 0 < δ ∧ ∀ (a' : V → P) (q' : K → P) (M L : V → V → F),
      Represents A rs B N (dr (ds.map t)) (dc (ds.map t)) M L →
      Motion (G++U) B S ds us zs t a a' q q' δ →
      (∃ k ∈ ds++us++zs, q' k < 0) ∨
        ∃ i j, M i j ≠ 0 ∧ a' i + a' j < sep S q' (ds++us++zs) i j := by
  let use := fun e => decide (e ∈ U)
  have sel : (G++U).filter use = U := by
    have l : G.filter use = [] :=
      List.filter_eq_nil_iff.mpr (fun e h => by simp [use,sepU e h])
    have r : U.filter use = U :=
      List.filter_eq_self.mpr (fun e h => by simp [use,h])
    rw [List.filter_append,l,r,List.nil_append]
  obtain ⟨limit,h⟩ := finite S us zs a q part nd old pos use (by rw [sel]; exact alt)
  have hi : ∃ δ : P, 0 < δ ∧ limit < δ := by
    by_cases p : limit < 0
    · exact ⟨eps,he,by grind⟩
    exact ⟨limit + eps,by grind,by grind⟩
  obtain ⟨δ,hδ,large⟩ := hi
  refine ⟨δ,hδ,?_⟩
  intro a' q' M L rep z
  apply Classical.byContradiction
  intro fail
  have nn : ∀ k ∈ ds++us++zs, 0 ≤ q' k := by
    intro k hk
    apply Classical.byContradiction
    intro ne
    exact fail (.inl ⟨k,hk,by grind⟩)
  have df : ∀ i j, M i j ≠ 0 → sep S q' (ds++us++zs) i j ≤ a' i + a' j := by
    intro i j nz
    apply Classical.byContradiction
    intro ne
    exact fail (.inr ⟨i,j,nz,by grind⟩)
  have le := h δ a' q' M L (by grind) rep z nn df
  grind

#print axioms exact_slope
#print axioms cap
#print axioms finite
#print axioms blocked
end ParityProgress
