import ParityConverse
import ParityTerminal

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
# Total fallback on the input matrix
The row and column labels share a type, but their lists and lengths can differ.
No efficiency claim is made for this direct enumeration and Laplace expansion.
-/
namespace ParityEnumerate
open Lean.Grind ParityTerminal ParityBridge ParityLayout ParityBud ParityOptimal ParityConverse
variable {V F P : Type}

def subsets : List V → List (List V)
  | [] => [[]]
  | x :: xs =>
    let t := subsets xs
    t ++ t.map (x :: ·)

theorem sub_mem (xs : List V) (use : V → Bool) : xs.filter use ∈ subsets xs := by
  induction xs with
  | nil => simp [subsets]
  | cons a xs ih =>
    rw [List.filter_cons,subsets]
    split
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,ih,rfl⟩))
    · exact List.mem_append.mpr (.inl ih)

theorem sub_part (xs : List V) (ys : List V) (h : ys ∈ subsets xs) :
    ∃ zs, xs.Perm (ys++zs) := by
  induction xs generalizing ys with
  | nil =>
    simp [subsets] at h
    subst ys
    exact ⟨[],.refl _⟩
  | cons x xs ih =>
    rw [subsets] at h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨zs,hz⟩ := ih ys h
      exact ⟨x::zs, (hz.cons x).trans List.perm_middle.symm⟩
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      obtain ⟨zs,hz⟩ := ih u hu
      exact ⟨zs,hz.cons x⟩

theorem size (xs : List V) : (subsets xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [subsets,List.length_append,List.length_map,List.length_cons,ih,Nat.pow_succ]
    omega

variable [Field F] [DecidableEq F] [DecidableEq V]
def feasible (A : V → V → F) (rs : List V) (B : Pairs V) : Bool :=
  let bs := ends B
  decide (bs.length = rs.length ∧ bs.Nodup ∧ minor A rs bs ≠ 0)

theorem feasible_iff (A : V → V → F) (rs : List V) (B : Pairs V)
    (hr : rs.Nodup) : feasible A rs B = true ↔ Basis A rs (ends B) := by
  simp only [feasible,decide_eq_true_eq]
  constructor
  · rintro ⟨he,hd,hn⟩
    exact ⟨he,hd,minor_free A rs _ hn⟩
  · rintro ⟨he,hd,h⟩
    exact ⟨he,hd,(minor_iff A rs _ hr hd he.symm).mpr h⟩

variable [LE P] [DecidableLE P]
def best (ok : V → Bool) (cost : V → P) : List V → Option V
  | [] => none
  | x::xs =>
    let rest := best ok cost xs
    if ok x then
      match rest with
      | none => some x
      | some y => if cost x ≤ cost y then some x else some y
    else rest

def BestSpec (ok : V → Bool) (cost : V → P) (xs : List V) : Option V → Prop
  | none => ∀ y ∈ xs, ok y ≠ true
  | some x => x ∈ xs ∧ ok x = true ∧ ∀ y ∈ xs, ok y = true → cost x ≤ cost y

variable [Std.IsLinearOrder P]
omit [DecidableEq V] in
theorem best_spec (ok : V → Bool) (cost : V → P) (xs : List V) :
    BestSpec ok cost xs (best ok cost xs) := by
  induction xs with
  | nil => simp [best,BestSpec]
  | cons x xs ih =>
    rw [best]
    cases h : best ok cost xs <;> rw [h] at ih <;>
      cases hx : ok x <;>
      simp only [hx,Bool.false_eq_true,↓reduceIte,BestSpec] at ih ⊢
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · simp [hx]
      · exact ih y hy
    · refine ⟨List.mem_cons_self,True.intro,?_⟩
      intro y hy hoy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact Std.le_refl _
      · exact False.elim (ih y hy hoy)
    · obtain ⟨hm,ho,hl⟩ := ih
      refine ⟨List.mem_cons_of_mem x hm, ho, ?_⟩
      intro y hy hoy
      rcases List.mem_cons.mp hy with rfl|hy
      · simp [hx] at hoy
      · exact hl y hy hoy
    · obtain ⟨hm,ho,hl⟩ := ih
      rename_i y0
      by_cases hc : cost x ≤ cost y0 <;> simp only [hc, ↓reduceIte]
      · have he := hc
        refine ⟨List.mem_cons_self,hx,?_⟩
        intro y hy hoy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact Std.le_refl _
        · exact Std.IsPreorder.le_trans _ _ _ he (hl y hy hoy)
      · have he := hc
        refine ⟨List.mem_cons_of_mem x hm, ho, ?_⟩
        intro y hy hoy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact Std.le_of_not_ge he
        · exact hl y hy hoy

variable [IntModule P]
def Correct (A : V → V → F) (rs : List V) (G : Pairs V) (w : V × V → P) :
    Option (Pairs V) → Prop
  | some B => Minimum A rs G w B
  | none => ∀ use : V × V → Bool, ¬ Basis A rs (ends (G.filter use))

def fallback (A : V → V → F) (rs : List V) (G : Pairs V) (w : V × V → P) :=
  best (feasible A rs) (price w) (subsets G)

theorem fallback_correct (A : V → V → F) (rs : List V) (G : Pairs V) (w : V × V → P)
    (hr : rs.Nodup) : Correct A rs G w (fallback A rs G w) := by
  have h : BestSpec (feasible A rs) (price w) (subsets G) (fallback A rs G w) :=
    best_spec _ _ _
  cases he : fallback A rs G w with
  | none =>
    rw [he] at h
    intro use hb
    exact h _ (sub_mem G use) ((feasible_iff _ _ _ hr).mpr hb)
  | some B =>
    rw [he] at h
    obtain ⟨hm,hb,hl⟩ := h
    exact ⟨sub_part _ _ hm,(feasible_iff _ _ _ hr).mp hb,
      fun use hu => hl _ (sub_mem G use) ((feasible_iff _ _ _ hr).mpr hu)⟩

#print axioms sub_mem
#print axioms sub_part
#print axioms size
#print axioms feasible_iff
#print axioms best_spec
#print axioms fallback_correct
end ParityEnumerate
