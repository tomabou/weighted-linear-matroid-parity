import ParityFree

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
# Trivial column kernel implies a nonzero Laplace determinant

There is no characteristic restriction.  The first-row cofactor vector is in
the kernel when the determinant vanishes. We show that at least one of its
entries is nonzero by deleting one row and a suitable column, using induction.
To see why repeated rows give zero even in characteristic two we prove the
square-zero law for Laplace expansion separately from anticommutation.
-/
namespace ParityRank
open Lean.Grind ParityOptimal
variable {V F : Type}
section Ring
variable [Field F]

def D (r : V → F) (g : List V → F) (xs : List V) := expand r g [] xs
def putFirst (x : V) (g : List V → F) (l : List V) := g (x::l)

theorem expand_prefix (r : V → F) (g : List V → F) (x : V) (pre xs : List V) :
    expand r g (x::pre) xs = expand r (putFirst x g) pre xs := by
  induction xs generalizing pre with
  | nil => rfl
  | cons a xs ih =>
    simp only [expand, List.cons_append, putFirst]
    exact congrArg (fun z => r a * g (x :: (pre ++ xs)) - z) (ih (pre ++ [a]))

theorem D_cons (r : V → F) (g : List V → F) (x : V) (xs : List V) :
    D r g (x::xs) = r x * g xs - D r (putFirst x g) xs := by
  exact congrArg (fun z => r x * g xs - z) (expand_prefix r g x [] xs)

theorem prefix_D (r : V → F) (g : List V → F) (x : V) :
    putFirst x (D r g) = fun l => r x * g l - D r (putFirst x g) l := by
  funext l
  exact D_cons r g x l

theorem D_sub (r : V → F) (g h : List V → F) (k : F) (xs : List V) :
    D r (fun ys => k * g ys - h ys) xs = k * D r g xs - D r h xs := by
  unfold D
  suffices eq : ∀ pre, expand r (fun ys => k * g ys - h ys) pre xs =
      k * expand r g pre xs - expand r h pre xs from eq []
  induction xs with
  | nil => intro pre; simp only [expand]; grind
  | cons a xs ih => intro pre; rw [expand, expand, expand, ih]; grind

theorem D_sq (r : V → F) (g : List V → F) (xs : List V) : D r (D r g) xs = 0 := by
  induction xs generalizing g with
  | nil => rfl
  | cons x xs ih =>
    rw [D_cons, prefix_D, D_sub, ih]
    grind

theorem D_swap (r s : V → F) (g : List V → F) (xs : List V) :
    D r (D s g) xs + D s (D r g) xs = 0 := by
  induction xs generalizing g with
  | nil => change (0 : F) + 0 = 0; grind
  | cons x xs ih =>
    rw [D_cons, D_cons s, prefix_D, prefix_D, D_sub, D_sub]
    have := ih (putFirst x g)
    grind

theorem D_zero (r : V → F) (g : List V → F) (xs : List V) (h : ∀ l, g l = 0) :
    D r g xs = 0 := by
  unfold D
  suffices eq : ∀ pre, expand r g pre xs = 0 from eq []
  induction xs with
  | nil => intro pre; rfl
  | cons x xs ih => intro pre; rw [expand, h, ih]; grind

theorem repeated (A : V → V → F) (x : V) (rs : List V) (hx : x ∈ rs) :
    ∀ cs, minor A (x::rs) cs = 0 := by
  induction rs with
  | nil => simp at hx
  | cons y rs ih =>
    intro cs
    change D (A x) (D (A y) (minor A rs)) cs = 0
    rcases List.mem_cons.mp hx with he|ht
    · subst x
      exact D_sq _ _ _
    · have h0 := D_zero (A y) (D (A x) (minor A rs)) cs (ih ht)
      have hs := D_swap (A x) (A y) (minor A rs) cs
      grind

theorem dot_cons (A : V → V → F) (c : V → F) (x y : V) (ys : List V) :
    dot A (y::ys) c x = A x y * c y + dot A ys c x := rfl

theorem dot_congr (A : V → V → F) (x : V) (cs : List V) (c d : V → F)
    (h : ∀ z ∈ cs, c z = d z) : dot A cs c x = dot A cs d x := by
  induction cs with
  | nil => rfl
  | cons y ys ih =>
    rw [dot_cons, dot_cons, h y List.mem_cons_self,
        ih (fun z hz => h z (List.mem_cons_of_mem y hz))]

theorem dot_neg (A : V → V → F) (x : V) (cs : List V) (c : V → F) :
    dot A cs (fun z => - c z) x = - dot A cs c x := by
  induction cs with
  | nil => change (0 : F) = -0; grind
  | cons y ys ih => rw [dot_cons, dot_cons, ih]; grind

theorem dot_sub (A : V → V → F) (x : V) (cs : List V) (c d : V → F) (k l : F) :
    dot A cs (fun z => k * c z - l * d z) x = k * dot A cs c x - l * dot A cs d x := by
  induction cs with
  | nil => change (0 : F) = k * 0 - l * 0; grind
  | cons y ys ih => rw [dot_cons, dot_cons, dot_cons, ih]; grind

variable [DecidableEq V]

def cofac (g : List V → F) : List V → V → F
  | [] => fun _ => 0
  | y::ys => fun z => if z = y then g ys else - cofac (putFirst y g) ys z

theorem dot_cofac (A : V → V → F) (x : V) (cs : List V) (hn : cs.Nodup) (g : List V → F) :
    dot A cs (cofac g cs) x = D (A x) g cs := by
  induction cs generalizing g with
  | nil => rfl
  | cons y ys ih =>
    have hn' := List.nodup_cons.mp hn
    have he : ∀ z ∈ ys, cofac g (y::ys) z = - cofac (putFirst y g) ys z := by
      intro z hz
      have hne : z ≠ y := fun heq => hn'.1 (heq ▸ hz)
      simp [cofac, hne]
    rw [dot_cons, D_cons,
      dot_congr A x ys _ (fun z => - cofac (putFirst y g) ys z) he,
      dot_neg, ih hn'.2]
    have hy : cofac g (y::ys) y = g ys := by simp [cofac]
    rw [hy]
    grind

theorem cofac_zero (cs : List V) (z : V) (hz : z ∈ cs) (g : List V → F)
    (h : cofac g cs z = 0) : g (cs.erase z) = 0 := by
  induction cs generalizing g with
  | nil => simp at hz
  | cons y ys ih =>
    by_cases he : z = y
    · subst z; simpa [cofac] using h
    · simp only [cofac, if_neg he] at h
      rw [List.erase_cons_tail (by simpa using (Ne.symm he))]
      exact ih ((List.mem_cons.mp hz).resolve_left he) (putFirst y g) (by grind)

def zeroAt (z : V) (c : V → F) (y : V) := if y = z then 0 else c y

theorem dot_zeroAt (A : V → V → F) (x : V) (cs : List V) (hn : cs.Nodup)
    (z : V) (c : V → F) :
    dot A cs (zeroAt z c) x = dot A (cs.erase z) c x := by
  induction cs with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨hy,hn'⟩ := List.nodup_cons.mp hn
    by_cases he : y = z
    · subst y
      have h : ∀ t ∈ ys, zeroAt z c t = c t := by
        intro t ht
        have hne : t ≠ z := fun heq => hy (heq ▸ ht)
        simp [zeroAt,hne]
      rw [dot_cons, List.erase_cons_head, dot_congr A x ys _ _ h]
      simp only [zeroAt,↓reduceIte]
      grind
    · have hz : zeroAt z c y = c y := by simp [zeroAt,he]
      rw [List.erase_cons_tail (by simpa using he), dot_cons, dot_cons, hz, ih hn']
end Ring

section Independence
variable [Field F] [DecidableEq V]

theorem free_erase (A : V → V → F) (rs cs : List V) (hd : cs.Nodup)
    (hf : Free A rs cs) (z : V) : Free A rs (cs.erase z) := by
  intro c hc t ht
  have hne : t ≠ z := fun heq => hd.not_mem_erase (heq ▸ ht)
  have h0 : ∀ u ∈ rs, dot A cs (zeroAt z c) u = 0 := by
    intro u hu
    rw [dot_zeroAt _ _ _ hd, hc _ hu]
  have := hf _ h0 t (List.mem_of_mem_erase ht)
  simpa [zeroAt, hne] using this

/-- If the remaining rows have a relation k, remove a column at which k is
    nonzero. Any other relation on the remaining columns can now be
    eliminated against k at the deleted row. -/
theorem erase_relation (A : V → V → F) (x : V) (rs cs : List V) (hd : cs.Nodup)
    (hf : Free A (x::rs) cs) (k : V → F)
    (hk : ∀ u ∈ rs, dot A cs k u = 0) (z : V) (hz : z ∈ cs) (hn : k z ≠ 0) :
    Free A rs (cs.erase z) := by
  intro c hc t ht
  let c₀ := zeroAt z c
  have h0 : ∀ u ∈ rs, dot A cs c₀ u = 0 := by
    intro u hu
    unfold c₀
    rw [dot_zeroAt _ _ _ hd, hc _ hu]
  let a := dot A cs k x
  let b := dot A cs c₀ x
  let mix : V → F := fun y => a * c₀ y - b * k y
  have hmix : ∀ u ∈ x::rs, dot A cs mix u = 0 := by
    intro u hu
    unfold mix
    rw [dot_sub]
    rcases List.mem_cons.mp hu with h|h
    · subst u; unfold a b; grind
    · rw [hk _ h, h0 _ h]; grind
  have hb : b = 0 := by
    have h := hf mix hmix z hz
    have hz' : c₀ z = 0 := by simp [c₀,zeroAt]
    unfold mix at h
    rw [hz'] at h
    have hi := Field.mul_inv_cancel hn
    grind
  have hfull : ∀ u ∈ x::rs, dot A cs c₀ u = 0 := by
    intro u hu
    rcases List.mem_cons.mp hu with h|h
    · subst u; exact hb
    · exact h0 _ h
  have hne : t ≠ z := fun heq => hd.not_mem_erase (heq ▸ ht)
  have := hf c₀ hfull t (List.mem_of_mem_erase ht)
  simpa [c₀,zeroAt,hne] using this

theorem free_tail (A : V → V → F) (x : V) (rs cs : List V) (hd : cs.Nodup)
    (hp : 0 < cs.length) (hf : Free A (x::rs) cs) :
    ∃ z ∈ cs, Free A rs (cs.erase z) := by
  by_cases h : Free A rs cs
  · obtain ⟨z,hz⟩ := List.exists_mem_of_length_pos hp
    exact ⟨z,hz,free_erase A rs cs hd h z⟩
  · unfold Free at h
    obtain ⟨k, hk⟩ := Classical.not_forall.mp h
    obtain ⟨hk,h⟩ := Classical.not_imp.mp hk
    obtain ⟨z,hz⟩ := Classical.not_forall.mp h
    obtain ⟨hz,hn⟩ := Classical.not_imp.mp hz
    exact ⟨z,hz,erase_relation A x rs cs hd hf k hk z hz hn⟩

theorem free_minor (A : V → V → F) (rs cs : List V)
    (hnr : rs.Nodup) (hnc : cs.Nodup) (he : rs.length = cs.length)
    (hf : Free A rs cs) : minor A rs cs ≠ 0 := by
  induction rs generalizing cs with
  | nil =>
    have hc := List.length_eq_zero_iff.mp he.symm
    subst cs
    exact Ne.symm Field.zero_ne_one
  | cons x xs ih =>
    intro hzero
    have hp : 0 < cs.length := by rw [← he, List.length_cons]; omega
    obtain ⟨z,hz,hf'⟩ := free_tail A x xs cs hnc hp hf
    have he' : xs.length = (cs.erase z).length := by
      rw [List.length_erase_of_mem hz, ← he, List.length_cons]
      omega
    have hn := ih _ (List.nodup_cons.mp hnr).2 (hnc.erase z) he' hf'
    have hk : ∀ u ∈ x::xs, dot A cs (cofac (minor A xs) cs) u = 0 := by
      intro u hu
      rw [dot_cofac _ _ _ hnc]
      change minor A (u::xs) cs = 0
      rcases List.mem_cons.mp hu with eq|ht
      · subst u; exact hzero
      · exact repeated _ _ _ ht _
    exact hn (cofac_zero _ _ hz _ (hf _ hk z hz))

end Independence

#print axioms expand_prefix
#print axioms D_cons
#print axioms prefix_D
#print axioms D_sub
#print axioms D_sq
#print axioms D_swap
#print axioms D_zero
#print axioms repeated
#print axioms dot_cons
#print axioms dot_congr
#print axioms dot_neg
#print axioms dot_sub
#print axioms dot_cofac
#print axioms cofac_zero
#print axioms dot_zeroAt
#print axioms free_erase
#print axioms erase_relation
#print axioms free_tail
#print axioms free_minor
end ParityRank
