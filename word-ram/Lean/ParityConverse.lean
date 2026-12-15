import ParityRank

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
# Solvability and the converse criterion

The square column injection constructed in ParityRank has a right inverse.
A nonzero Laplace minor implies a trivial column kernel via the contraction
of a linear dependence into the alternating determinant.
-/
namespace ParityConverse
open Lean.Grind ParityOptimal ParityRank
variable {V F : Type} [Field F]

section Solve
variable [DecidableEq V]

theorem dot_pivot (A : V → V → F) (cs : List V) (hnc : cs.Nodup)
    (z : V) (hz : z ∈ cs) (u : V) :
    dot A cs (fun y => if y = z then 1 else 0) u = A u z := by
  induction cs with
  | nil => simp at hz
  | cons y ys ih =>
    rw [dot_cons]
    obtain ⟨hyn, ht⟩ := List.nodup_cons.mp hnc
    by_cases he : y = z
    · subst y
      have heq : ∀ y ∈ ys, (if y = z then (1:F) else 0) = 0 := by
        intro a ha
        exact if_neg (fun (h : a = z) => hyn (h ▸ ha))
      rw [dot_congr _ _ _ _ (fun _ => 0) heq]
      have hz0 : ∀ l, dot A l (fun _ => 0) u = 0 := by
        intro l
        induction l with
        | nil => rfl
        | cons _ _ h => rw [dot_cons, h]; grind
      rw [hz0, if_pos rfl]
      grind
    · have hi := ih ht ((List.mem_cons.mp hz).resolve_left (Ne.symm he))
      rw [hi, if_neg he]
      grind

theorem free_solve (A : V → V → F) (rs cs : List V) (hnc : cs.Nodup)
    (he : rs.length = cs.length) (hf : Free A rs cs) (b : V → F) :
    ∃ solve : V → F, ∀ x ∈ rs, dot A cs solve x = b x := by
  induction rs generalizing cs b with
  | nil => exact ⟨fun _ => 0, by simp⟩
  | cons x xs ih =>
    have hp : 0 < cs.length := by rw [← he,List.length_cons]; omega
    obtain ⟨z,hz,hf'⟩ := free_tail A x xs cs hnc hp hf
    have he' : xs.length = (cs.erase z).length := by
      rw [List.length_erase_of_mem hz, ← he, List.length_cons]; omega
    have solveTail := ih (cs.erase z) (hnc.erase z) he' hf'
    obtain ⟨w,hw⟩ := solveTail b
    obtain ⟨v,hv⟩ := solveTail (fun u => A u z)
    let f := zeroAt z w
    let e : V → F := fun t => if t = z then 1 else 0
    let k : V → F := fun t => 1 * e t - 1 * zeroAt z v t
    have hk : ∀ u ∈ xs, dot A cs k u = 0 := by
      intro u hu
      unfold k
      rw [dot_sub, dot_zeroAt _ _ _ hnc, hv u hu]
      have := dot_pivot A cs hnc z hz u
      unfold e; rw [this]; grind
    have hn : dot A cs k x ≠ 0 := by
      intro h
      have hfull : ∀ u ∈ x::xs, dot A cs k u = 0 := by
        intro u hu
        rcases List.mem_cons.mp hu with eq|hy
        · subst u; exact h
        · exact hk _ hy
      have hh := hf _ hfull z hz
      simp only [k, e, zeroAt, ↓reduceIte] at hh
      have hne : (0:F) ≠ 1 := Field.zero_ne_one
      grind
    let a := (dot A cs f x - b x) * (dot A cs k x)⁻¹
    refine ⟨fun y => 1 * f y - a * k y, ?_⟩
    intro u hu
    rw [dot_sub]
    rcases List.mem_cons.mp hu with eq|hy
    · subst u
      have := Field.mul_inv_cancel hn
      unfold a
      grind
    · rw [hk _ hy]
      unfold f
      rw [dot_zeroAt _ _ _ hnc, hw u hy]
      grind

end Solve

/-- Alternation includes an explicit diagonal condition, to handle characteristic two. -/
def Alt (g : List V → F) :=
  (∀ (pre ys : List V) (x : V), g (pre ++ x::x::ys) = 0) ∧
  (∀ (pre ys : List V) (x y : V), g (pre ++ x::y::ys) + g (pre ++ y::x::ys) = 0)

theorem pre_alt (g : List V → F) (hg : Alt g) (x : V) : Alt (putFirst x g) :=
  ⟨fun pre ys a => hg.1 (x::pre) ys a, fun pre ys a b => hg.2 (x::pre) ys a b⟩

theorem D_add (r : V → F) (g h : List V → F) (k : F) (xs : List V) :
    D r (fun ys => k * g ys + h ys) xs = k * D r g xs + D r h xs := by
  unfold D
  suffices eq : ∀ pre, expand r (fun ys => k * g ys + h ys) pre xs =
      k * expand r g pre xs + expand r h pre xs from eq []
  induction xs with
  | nil => intro pre; simp only [expand]; grind
  | cons a xs ih => intro pre; rw [expand, expand, expand, ih]; grind

theorem D_add_zero (r : V → F) (g h : List V → F) (hs : ∀ l, g l + h l = 0)
    (xs : List V) : D r g xs + D r h xs = 0 := by
  have h0 : ∀ l, (1:F) * g l + h l = 0 := by
    intro l
    have := hs l
    grind
  have h' := D_zero r (fun l => 1 * g l + h l) xs h0
  rw [D_add] at h'
  grind

theorem D_alt (r : V → F) (g : List V → F) (hg : Alt g) : Alt (D r g) := by
  constructor
  · intro pre ys x
    induction pre generalizing g with
    | nil =>
      rw [List.nil_append, D_cons, D_cons, D_zero r (putFirst x (putFirst x g)) ys (fun l => hg.1 [] l x)]
      simp only [putFirst]
      grind
    | cons z pre ih =>
      rw [List.cons_append, D_cons, hg.1, ih _ (pre_alt g hg z)]
      grind
  · intro pre ys x y
    induction pre generalizing g with
    | nil =>
      rw [List.nil_append, List.nil_append, D_cons, D_cons, D_cons, D_cons]
      have h := D_add_zero r (putFirst y (putFirst x g)) (putFirst x (putFirst y g))
        (fun l => hg.2 [] l x y) ys
      simp only [putFirst] at *
      grind
    | cons z pre ih =>
      rw [List.cons_append, List.cons_append, D_cons, D_cons]
      have h := ih _ (pre_alt g hg z)
      have h' := hg.2 pre ys x y
      grind

theorem minor_alt (A : V → V → F) (rs : List V) : Alt (minor A rs) := by
  induction rs with
  | nil =>
    constructor
    · intro pre ys x; cases pre <;> rfl
    · intro pre ys x y; cases pre <;> change (0 : F) + 0 = 0 <;> grind
  | cons x xs ih => exact D_alt (A x) _ ih

theorem front_zero (g : List V → F) (hg : Alt g) (pre ys : List V) (x : V) :
    g (pre ++ x :: ys) = 0 ↔ g (x :: (pre ++ ys)) = 0 := by
  induction pre generalizing g with
  | nil => simp
  | cons y pre ih =>
    have ht := ih _ (pre_alt g hg y)
    have hp := hg.2 [] (pre ++ ys) y x
    simp only [putFirst, List.nil_append, List.cons_append] at ht hp ⊢
    grind

theorem repeated_column (g : List V → F) (hg : Alt g) (ys : List V)
    (x : V) (h : x ∈ ys) : g (x::ys) = 0 := by
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem h
  exact (front_zero g hg pre (x::post) x).mp (hg.1 pre post x)

/-- Evaluate an alternating form with the linear combination c in front. -/
def contract (c : V → F) (cs : List V) (g : List V → F) (ys : List V) :=
  (cs.map (fun x => c x * g (x::ys))).sum

theorem contract_cons (c : V → F) (z : V) (cs : List V) (g : List V → F) (ys : List V) :
    contract c (z::cs) g ys = c z * g (z::ys) + contract c cs g ys := rfl

theorem contract_zero (c : V → F) (cs : List V) (g : List V → F) (ys : List V)
    (h : ∀ z ∈ cs, g (z::ys) = 0) : contract c cs g ys = 0 := by
  induction cs with
  | nil => rfl
  | cons z cs ih =>
    rw [contract_cons, h z List.mem_cons_self,
        ih (fun u hu => h u (List.mem_cons_of_mem z hu))]
    grind

theorem contract_D (A : V → V → F) (x : V) (c : V → F) (cs : List V)
    (g : List V → F) (ys : List V) :
    contract c cs (D (A x) g) ys =
      dot A cs c x * g ys - D (A x) (contract c cs g) ys := by
  induction cs with
  | nil =>
    rw [D_zero (A x) (contract c [] g) ys (fun _ => rfl)]
    change (0:F) = 0 * g ys - 0
    grind
  | cons z cs ih =>
    have h : contract c (z::cs) g =
        fun zs => c z * putFirst z g zs + contract c cs g zs := rfl
    rw [contract_cons, D_cons, ih, dot_cons, h, D_add]
    grind

theorem contract_annihilates (A : V → V → F) (c : V → F) (rs cs : List V)
    (hc : ∀ u ∈ rs, dot A cs c u = 0) :
    ∀ ys, contract c cs (minor A rs) ys = 0 := by
  induction rs with
  | nil => intro ys; exact contract_zero _ _ _ _ (fun _ _ => rfl)
  | cons x xs ih =>
    intro ys
    change contract c cs (D (A x) (minor A xs)) ys = 0
    rw [contract_D, hc x List.mem_cons_self,
        D_zero _ _ _ (ih (fun u hu => hc u (List.mem_cons_of_mem x hu)))]
    grind

variable [DecidableEq V]

theorem contract_erase (c : V → F) (cs : List V) (g : List V → F) (ys : List V)
    (z : V) (hz : z ∈ cs) :
    contract c cs g ys = c z * g (z::ys) + contract c (cs.erase z) g ys := by
  induction cs with
  | nil => simp at hz
  | cons y cs ih =>
    by_cases he : y = z
    · subst y; rw [contract_cons, List.erase_cons_head]
    · rw [List.erase_cons_tail (by simpa using he), contract_cons, contract_cons,
          ih ((List.mem_cons.mp hz).resolve_left (Ne.symm he))]
      grind

theorem minor_free (A : V → V → F) (rs cs : List V) (hne : minor A rs cs ≠ 0) :
    Free A rs cs := by
  intro c hc z hz
  have hg := minor_alt A rs
  have h := contract_annihilates A c rs cs hc (cs.erase z)
  rw [contract_erase _ _ _ _ _ hz,
      contract_zero c (cs.erase z) _ _ (fun y hy => repeated_column _ hg _ y hy)] at h
  have hfront : minor A rs (z::cs.erase z) ≠ 0 := by
    obtain ⟨pre,post,_,h1,h2⟩ := List.exists_erase_eq hz
    rw [h2]
    intro hz'
    exact hne (h1.symm ▸ (front_zero _ hg pre post z).mpr hz')
  have := Field.mul_inv_cancel hfront
  grind

theorem minor_solve (A : V → V → F) (rs cs : List V) (hnc : cs.Nodup)
    (he : rs.length = cs.length) (hne : minor A rs cs ≠ 0) (b : V → F) :
    ∃ solve : V → F, ∀ x ∈ rs, dot A cs solve x = b x :=
  free_solve A rs cs hnc he (minor_free A rs cs hne) b

theorem minor_iff (A : V → V → F) (rs cs : List V)
    (hnr : rs.Nodup) (hnc : cs.Nodup) (he : rs.length = cs.length) :
    minor A rs cs ≠ 0 ↔ Free A rs cs :=
  ⟨minor_free A rs cs, free_minor A rs cs hnr hnc he⟩

#print axioms dot_pivot
#print axioms free_solve
#print axioms pre_alt
#print axioms D_add
#print axioms D_add_zero
#print axioms D_alt
#print axioms minor_alt
#print axioms front_zero
#print axioms repeated_column
#print axioms contract_cons
#print axioms contract_zero
#print axioms contract_D
#print axioms contract_annihilates
#print axioms contract_erase
#print axioms minor_free
#print axioms minor_solve
#print axioms minor_iff
end ParityConverse
