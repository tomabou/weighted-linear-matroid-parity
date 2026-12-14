import ParityCheck

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
# Infeasibility certificates for parity bases

Original pairs have cost zero. An extended instance also admits artificial
pairs. A strictly positive certified minimum then excludes every original
parity basis. The soundness argument does not need a prescribed artificial
matrix or positive weights outside the original pairs.
-/
namespace ParityNo
open Lean.Grind ParityLayout ParityBridge ParityBud ParityCheck
variable {R V F J : Type} [Field F]

theorem odd_no (A : R → V → F) (rs : List R) (G : Pairs V) (ho : rs.length % 2 = 1) :
    ∀ use : V × V → Bool, ¬ Basis A rs (ends (G.filter use)) := by
  intro use h
  rw [←h.1, ends_len] at ho
  omega

theorem zero_price (w : V × V → Int) (G : Pairs V) (hw : ∀ e ∈ G, w e = 0) :
    price w G = 0 := by
  unfold price
  induction G with
  | nil => rfl
  | cons e G ih =>
    rw [List.map_cons, List.sum_cons, hw e List.mem_cons_self, Int.zero_add]
    exact ih fun x hx => hw x (List.mem_cons_of_mem e hx)

variable [DecidableEq V]

theorem extend_selection (G U : Pairs V) (hd : ∀ e ∈ G, e ∉ U) (use : V × V → Bool) :
    (G++U).filter (fun e => if e ∈ U then false else use e) = G.filter use := by
  rw [List.filter_append, List.filter_eq_nil_iff.mpr
    (show ∀ e ∈ U, ¬ (if e ∈ U then false else use e) = true from
      fun e he => by simp [he]), List.append_nil]
  exact List.filter_congr fun e he => if_neg (hd e he)

/-- The artificial pairs alone provide a feasible starting point if their
columns, in any order, form the identity. -/
theorem identity_basis (A : R → V → F) (rs : List R) (U : Pairs V)
    (hs : 2 * U.length = rs.length) (hn : (ends U).Nodup)
    (hi : ∀ x ∈ ends U, ∃ i ∈ rs, ∀ y ∈ ends U, A i y = if x = y then 1 else 0) :
    Basis A rs (ends U) := by
  refine ⟨(ends_len U).trans hs, hn, ?_⟩
  intro b hz x hx
  obtain ⟨i, hr, h⟩ := hi x hx
  rw [←pick (ends U) b x hx hn]
  refine Eq.trans ?_ (hz i hr)
  exact congr_lin _ (fun y hy => by rw [h y hy])

theorem select_artificial (G U : Pairs V) (hd : ∀ e ∈ G, e ∉ U) :
    (G++U).filter (fun e => decide (e ∈ U)) = U := by
  rw [List.filter_append, List.filter_eq_nil_iff.mpr
    (show ∀ e ∈ G, ¬ decide (e ∈ U) = true from fun e he => by simp [hd e he]),
    List.nil_append]
  exact List.filter_eq_self.mpr fun _ he => decide_eq_true he

omit [DecidableEq V] in
theorem fst_mem_ends (e : V × V) (G : Pairs V) (he : e ∈ G) : e.1 ∈ ends G := by
  induction G with
  | nil => simp at he
  | cons a G ih =>
    rcases a with ⟨x,y⟩
    rcases List.mem_cons.mp he with eq | ht
    · subst e
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (List.mem_cons_of_mem y (ih ht))

omit [DecidableEq V] in
theorem nonnegative_price (w : V × V → Int) (B : Pairs V) (h : ∀ e ∈ B, 0 ≤ w e) :
    0 ≤ price w B ∧ (price w B ≤ 0 → ∀ e ∈ B, w e = 0) := by
  unfold price
  induction B with
  | nil => simp
  | cons e B ih =>
    have he := h e List.mem_cons_self
    obtain ⟨hs,hz⟩ := ih (fun x hx => h x (List.mem_cons_of_mem e hx))
    rw [List.map_cons, List.sum_cons]
    refine ⟨by omega, ?_⟩
    intro ht x hx
    rcases List.mem_cons.mp hx with eq | hx'
    · subst x
      omega
    · exact hz (by omega) x hx'

variable [DecidableEq F] [DecidableEq J]

theorem accept_no (A : R → V → F) (rs : List R) (G U : Pairs V) (w : V × V → Int)
    (B : Pairs V) (z : Data R V F Int J) (hd : ∀ e ∈ G, e ∉ U)
    (hw : ∀ e ∈ G, w e = 0) (ha : accept A rs (G++U) w B z = true)
    (hp : 0 < price w B) :
    ∀ use : V × V → Bool, ¬ Basis A rs (ends (G.filter use)) := by
  intro use h
  have hmin := (sound _ _ _ _ _ _ ha).2.2 (fun e => if e ∈ U then false else use e)
  rw [extend_selection G U hd use, zero_price w (G.filter use)
    (fun e he => hw e (List.mem_filter.mp he).1)] at hmin
  exact Int.not_le.mpr hp (hmin h)

/-- A nonpositive certified optimum gives a concrete original selector
when every artificial pair has strictly positive weight. -/
theorem accept_original (A : R → V → F) (rs : List R) (G U : Pairs V) (w : V × V → Int)
    (B : Pairs V) (z : Data R V F Int J) (hw : ∀ e ∈ G, w e = 0)
    (hu : ∀ e ∈ U, 0 < w e) (ha : accept A rs (G++U) w B z = true)
    (hp : price w B ≤ 0) :
    Basis A rs (ends (G.filter (fun e => decide (e ∈ B)))) := by
  have basis := (sound _ _ _ _ _ _ ha).2.1
  unfold accept at ha
  dsimp only at ha
  obtain ⟨part,nd,_⟩ := _root_.of_decide_eq_true ha
  have hn := (List.nodup_append.mp nd).1
  have nonneg : ∀ e ∈ B, 0 ≤ w e := by
    intro e he
    have hm := part.mem_iff.mpr (List.mem_append.mpr (.inl he))
    rcases List.mem_append.mp hm with hg | hx
    · rw [hw e hg]
      exact Int.le_refl 0
    · exact Int.le_of_lt (hu e hx)
  have zero := (nonnegative_price w B nonneg).2 hp
  let use := fun e => decide (e ∈ B)
  have empU : U.filter use = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he hb
    exact (Int.ne_of_gt (hu e he)) (zero e (of_decide_eq_true hb))
  have empN : z.N.filter use = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he hb
    exact no_overlap hn (fst_mem_ends e z.N he) (fst_mem_ends e B (of_decide_eq_true hb))
  have full : B.filter use = B := List.filter_eq_self.mpr fun e he => decide_eq_true he
  have eq := part.filter use
  rw [List.filter_append, List.filter_append, empU, empN, full, List.append_nil,
    List.append_nil] at eq
  exact ParityTerminal.basis_perm _ _ basis (ends_perm eq.symm)

theorem accept_no_iff (A : R → V → F) (rs : List R) (G U : Pairs V) (w : V × V → Int)
    (B : Pairs V) (z : Data R V F Int J) (hw : ∀ e ∈ G, w e = 0)
    (hu : ∀ e ∈ U, 0 < w e) (ha : accept A rs (G++U) w B z = true) :
    0 < price w B ↔ ∀ use : V × V → Bool, ¬ Basis A rs (ends (G.filter use)) := by
  have hd : ∀ e ∈ G, e ∉ U := fun e he h => Int.ne_of_gt (hu e h) (hw e he)
  refine ⟨accept_no _ _ _ _ _ _ _ hd hw ha, ?_⟩
  intro h
  apply Int.not_le.mp
  intro hp
  exact h _ (accept_original A rs G U w B z hw hu ha hp)

#print axioms odd_no
#print axioms zero_price
#print axioms extend_selection
#print axioms identity_basis
#print axioms select_artificial
#print axioms fst_mem_ends
#print axioms nonnegative_price
#print axioms accept_no
#print axioms accept_original
#print axioms accept_no_iff
end ParityNo
