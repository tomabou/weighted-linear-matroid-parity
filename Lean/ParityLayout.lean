import ParityBridge

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Pair selections, oriented dummy rows/columns, and cut parity for the
    terminal certificate. Lists are in input order within each part. -/
namespace ParityLayout
open ParityBud
variable {V K : Type}

abbrev Pairs (V : Type) := List (V × V)
def dr (d : Pairs V) := d.map Prod.fst
def dc (d : Pairs V) := d.map Prod.snd

theorem ends_append (u v : Pairs V) : ends (u++v) = ends u ++ ends v := by
  induction u with
  | nil => rfl
  | cons e u ih =>
    rcases e with ⟨x,y⟩
    simp only [List.cons_append,ends,ih]

theorem ends_len (u : Pairs V) : (ends u).length = 2*u.length := by
  induction u with
  | nil => rfl
  | cons e u ih =>
    rcases e with ⟨x,y⟩
    simp only [ends,List.length_cons]
    omega

theorem ends_sub {u v : Pairs V} (h : u.Sublist v) : (ends u).Sublist (ends v) := by
  induction h with
  | slnil => exact .refl _
  | cons a _ ih =>
    rcases a with ⟨x,y⟩
    exact (ih.cons y).cons x
  | cons_cons a _ ih =>
    rcases a with ⟨x,y⟩
    exact (ih.cons_cons y).cons_cons x

theorem split_dummy (d : Pairs V) : (dr d ++ dc d).Perm (ends d) := by
  induction d with
  | nil => exact .refl _
  | cons e d ih =>
    rcases e with ⟨x,y⟩
    exact (List.perm_middle.trans (ih.cons y)).cons x

theorem grouping (x y d e : List V) :
    ((x++d)++(y++e)).Perm ((x++y)++(d++e)) := by
  have h : (d++y).Perm (y++d) := List.perm_append_comm
  simpa only [List.append_assoc] using (h.append_right e).append_left x

theorem arrange (x y d : Pairs V) :
    ((ends x++dr d)++(ends y++dc d)).Perm (ends x++ends y++ends d) :=
  (grouping _ _ _ _).trans ((split_dummy d).append_left _)

theorem filter_split (u : List V) (p : V → Bool) :
    u.Perm (u.filter p ++ u.filter (fun x => !(p x))) := by
  induction u with
  | nil => exact .refl _
  | cons x u ih =>
    cases hp : p x
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (ih.cons x).trans List.perm_middle.symm
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
        List.cons_append]
      exact ih.cons x

theorem ends_perm {u v : Pairs V} (h : u.Perm v) : (ends u).Perm (ends v) := by
  induction h with
  | nil => exact .refl _
  | cons a _ ih =>
    rcases a with ⟨x,y⟩
    exact (ih.cons y).cons x
  | swap a b l =>
    rcases a with ⟨x,y⟩
    rcases b with ⟨z,t⟩
    exact (List.perm_append_comm (l₁:=[z,t]) (l₂:=[x,y])).append_right (ends l)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem no_cross (s : V → Bool) (u : Pairs V)
    (h : ∀ e ∈ u, s e.1 = s e.2) : crosses s u = 0 := by
  induction u with
  | nil => rfl
  | cons a us ih =>
    rcases a with ⟨x,y⟩
    have he : s x = s y := h _ List.mem_cons_self
    simp only [crosses, if_pos he, Nat.zero_add]
    exact ih (fun e he' => h e (List.mem_cons_of_mem _ he'))

theorem own_dummy (s : V → Bool) (t : K → V × V) (c : K) (cs : List K)
    (hn : cs.Nodup) (hc : c ∈ cs)
    (h : ∀ j ∈ cs, (s (t j).1 ≠ s (t j).2 ↔ c = j)) :
    crosses s (cs.map t) = 1 := by
  induction cs with
  | nil => simp at hc
  | cons a cs ih =>
    have head := h a List.mem_cons_self
    have htail := fun j hj => h j (List.mem_cons_of_mem a hj)
    rw [List.map_cons,show t a = ((t a).1,(t a).2) from rfl, crosses]
    rcases List.mem_cons.mp hc with eq|hm
    · rw [if_neg (head.mpr eq)]
      have rest : crosses s (cs.map t) = 0 := by
        apply no_cross
        intro e he
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
        apply Classical.byContradiction
        intro hno
        have haj := eq.symm.trans ((htail j hj).mp hno)
        exact (List.nodup_cons.mp hn).1 (haj.symm ▸ hj)
      rw [rest]
    · have ne : c ≠ a := fun ha => (List.nodup_cons.mp hn).1 (ha ▸ hm)
      have hs : s (t a).1 = s (t a).2 :=
        Classical.byContradiction (fun he => ne (head.mp he))
      rw [if_pos hs, Nat.zero_add]
      exact ih (List.nodup_cons.mp hn).2 hm htail

#print axioms ends_append
#print axioms ends_len
#print axioms ends_sub
#print axioms split_dummy
#print axioms grouping
#print axioms arrange
#print axioms filter_split
#print axioms ends_perm
#print axioms no_cross
#print axioms own_dummy
end ParityLayout
