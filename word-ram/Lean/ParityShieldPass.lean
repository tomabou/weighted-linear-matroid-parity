import ParityFixDual

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Tight interior entries during the normalized repairs.
The new gates lie outside the retained positive cut. The old gates
are swept in reverse order. Any tight candidate for an extra bud
edge has no exterior neighbor before that sweep and keeps this property. -/
namespace ParityShieldPass
open Lean.Grind ParityPeelPass ParityPeelMixed ParityBud ParityFixDual
variable {V F P K : Type} [Field F] [IntModule P]
  {p t : Gate V} {M : V → V → F} {Q : V → V → P} {u : V → P}
  {ps xs ys : List (Gate V)} {i j : V}

/-- A row with zero slack to a column bud is silent outside its gate.
For a row bud the transposed condition applies. -/
def Quiet (M : V → V → F) (Q : V → V → P) (u : V → P) (p : Gate V) :=
  Secure M p ∧
  (p.tipRow = true → ∀ i, useR p i → Q i p.col = -u i + u p.col →
    ∀ j, ¬inside p j → M i j = 0) ∧
  (p.tipRow = false → ∀ j, useC p j → Q p.row j = -u p.row + u j →
    ∀ i, ¬inside p i → M i j = 0)

variable [DecidableEq V]
theorem keep (b : Before p t) (h : Quiet M Q u p) (hp : Pivot M t) :
    Quiet (fix M t) Q u p := by
  refine ⟨keep_tip b h.1 hp,?_,?_⟩
  · intro s i e a j out
    have v := h.2.1 s i e a
    rw [same hp _ _ (.inl (v _ b.outC)),v _ out]
  · intro s j e a i out
    have v := h.2.2 s j e a
    rw [same hp _ _ (.inr (v _ b.outR)),v _ out]

omit [DecidableEq V] in
theorem boundary (h : Quiet M Q u p) :
    (∀ i, useR p i → Q i p.col = -u i + u p.col → M i p.col = 0) ∧
    (∀ j, useC p j → Q p.row j = -u p.row + u j → M p.row j = 0) := by
  have sec := h.1.2
  cases side : p.tipRow
  · simp only [side,Bool.false_eq_true,↓reduceIte] at sec
    exact ⟨fun i e _ => sec i e.1 e.2,
      fun j e a => h.2.2 side j e a _ (by simp [inside,p.mr,side])⟩
  · simp only [side,↓reduceIte] at sec
    exact ⟨fun i e a => h.2.1 side i e a _ (by simp [inside,p.mc,side]),
      fun j e _ => sec j e.1 e.2⟩

theorem keep_list (prior : ∀ t ∈ ps, Before p t) (h : Quiet M Q u p)
    (l : legal M ps) : Quiet (run M ps) Q u p := by
  induction ps generalizing M with
  | nil => exact h
  | cons t ts ih =>
    exact ih (fun _ ht => prior _ (List.mem_cons_of_mem _ ht))
      (keep (prior t List.mem_cons_self) h l.1) l.2

variable [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {S : K → V → Bool} {cs : List K} {q : K → P} {J : K}

theorem old_fix (nn : ∀ k ∈ cs, 0 ≤ q k) (s : Shape S cs p)
    (eq : sep S q cs p.row p.col = -u p.row + u p.col)
    (ok : Feas M (sep S q cs) u) (h : Quiet M (sep S q cs) u p)
    (tight : sep S q cs i j = -u i + u j) : fix M p i j = M i j := by
  apply Classical.byContradiction
  intro ne
  have x : M i p.col ≠ 0 := fun e => ne (same h.1.1 _ _ (.inl e))
  have y : M p.row j ≠ 0 := fun e => ne (same h.1.1 _ _ (.inr e))
  have use : useR p i ∨ useC p j := by
    apply Classical.byContradiction
    intro e
    exact ne ((value_fix h.1.1 _ _).trans (if_neg e))
  have r := rectangle nn s (Or.imp And.left And.left use)
  have a := ok _ _ x
  have b := ok _ _ y
  rcases use with c|c
  · exact x ((boundary h).1 _ c (by grind))
  · exact y ((boundary h).2 _ c (by grind))

theorem old_pass (nn : ∀ k ∈ cs, 0 ≤ q k) (s : ∀ p ∈ ps, Shape S cs p)
    (eq : ∀ p ∈ ps, sep S q cs p.row p.col = -u p.row + u p.col)
    (ok : Feas M (sep S q cs) u) (o : ps.Pairwise (fun p t => Before t p))
    (h : ∀ p ∈ ps, Quiet M (sep S q cs) u p) (tight : sep S q cs i j = -u i + u j) :
    run M ps i j = M i j := by
  induction ps generalizing M with
  | nil => rfl
  | cons p ps ih =>
    have v := h p List.mem_cons_self
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp o
    have a := s p List.mem_cons_self
    have b := eq p List.mem_cons_self
    have k := ih (fun _ hp => s _ (List.mem_cons_of_mem _ hp))
      (fun _ hp => eq _ (List.mem_cons_of_mem _ hp)) (step nn a b ok v.1.1) tail
      (fun _ hp => keep (head _ hp) (h _ (List.mem_cons_of_mem _ hp)) v.1.1)
    exact k.trans (old_fix nn a b ok v tight)

omit [DecidableEq V] in
theorem barrier (nn : ∀ k ∈ cs, 0 ≤ q k) (s : Shape S cs p)
    (hit : p.mark i = true ∨ p.mark j = false) (mem : J ∈ cs)
    (side : S J i = S J j) (out : S J p.row = S J p.col) (diff : S J i ≠ S J p.row) :
    sep S q cs i j + sep S q cs p.row p.col + (q J + q J) ≤
      sep S q cs i p.col + sep S q cs p.row j := by
  induction cs with
  | nil => contradiction
  | cons k ks ih =>
    have n := fun t ht => nn t (List.mem_cons_of_mem k ht)
    have v : Shape S ks p := fun t ht => s t (List.mem_cons_of_mem k ht)
    rcases List.mem_cons.mp mem with e|e
    · subst k
      have := rectangle n v hit
      simp only [sep,←side,←out,if_neg diff,if_neg (Ne.symm diff)]
      grind
    · have := ih n v e
      have := cut (S k) (q k) (nn k List.mem_cons_self) (s k List.mem_cons_self) hit
      simp only [sep]
      grind

theorem new_fix (nn : ∀ k ∈ cs, 0 ≤ q k) (s : Shape S cs p)
    (eq : sep S q cs p.row p.col = -u p.row + u p.col)
    (ok : Feas M (sep S q cs) u) (l : Pivot M p)
    (mem : J ∈ cs) (side : S J i = S J j)
    (out : S J p.row = S J p.col) (diff : S J i ≠ S J p.row)
    (tight : -u i + u j < sep S q cs i j + (q J + q J)) :
    fix M p i j = M i j := by
  apply Classical.byContradiction
  intro ne
  have a := ok i p.col (fun e => ne (same l _ _ (.inl e)))
  have b := ok p.row j (fun e => ne (same l _ _ (.inr e)))
  have use : useR p i ∨ useC p j := by
    apply Classical.byContradiction
    intro e
    exact ne ((value_fix l _ _).trans (if_neg e))
  have := barrier nn s (Or.imp And.left And.left use) mem side out diff
  grind

theorem new_pass (nn : ∀ k ∈ cs, 0 ≤ q k) (s : ∀ p ∈ ps, Shape S cs p)
    (eq : ∀ p ∈ ps, sep S q cs p.row p.col = -u p.row + u p.col)
    (ok : Feas M (sep S q cs) u) (l : legal M ps)
    (mem : J ∈ cs) (side : S J i = S J j)
    (off : ∀ p ∈ ps, S J p.row = S J p.col ∧ S J i ≠ S J p.row)
    (tight : -u i + u j < sep S q cs i j + (q J + q J)) :
    run M ps i j = M i j := by
  induction ps generalizing M with
  | nil => rfl
  | cons p ps ih =>
    have a := s p List.mem_cons_self
    have b := eq p List.mem_cons_self
    have c := off p List.mem_cons_self
    have k := ih (fun _ hp => s _ (List.mem_cons_of_mem _ hp))
      (fun _ hp => eq _ (List.mem_cons_of_mem _ hp)) (step nn a b ok l.1) l.2
      (fun _ hp => off _ (List.mem_cons_of_mem _ hp))
    exact k.trans (new_fix nn a b ok l.1 mem side c.1 c.2 tight)

omit [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem legal_head (l : legal M (xs++ys)) : legal M xs := by
  induction xs generalizing M with
  | nil => trivial
  | cons p ps ih => exact ⟨l.1,ih l.2⟩

theorem program_stable (nn : ∀ k ∈ cs, 0 ≤ q k)
    (s : ∀ p ∈ xs++ys, Shape S cs p)
    (eq : ∀ p ∈ xs++ys, sep S q cs p.row p.col = -u p.row + u p.col)
    (ok : Feas M (sep S q cs) u) (l : legal M (program xs ys))
    (prior : (xs++ys).Pairwise Before) (silent : ∀ p ∈ xs, Quiet M (sep S q cs) u p)
    (mem : J ∈ cs) (pos : 0 < q J) (side : S J i = S J j)
    (off : ∀ p ∈ ys, S J p.row = S J p.col ∧ S J i ≠ S J p.row)
    (tight : sep S q cs i j = -u i + u j) :
    run M (program xs ys) i j = M i j := by
  rw [program,List.reverse_append,←List.append_assoc] at l ⊢
  have front := legal_head l
  have sub (p : Gate V) (h : p ∈ ys++ys.reverse) : p ∈ ys := by simpa using h
  have inc : ∀ p ∈ ys++ys.reverse, p ∈ xs++ys := fun p h => List.mem_append.mpr (.inr (sub p h))
  have a := fun p h => s p (inc p h)
  have b := fun p h => eq p (inc p h)
  have f := new_pass nn a b ok front mem side (fun p h => off p (sub p h)) (by grind)
  have g := preserve nn a b ok front
  obtain ⟨ord,_,pr⟩ := List.pairwise_append.mp prior
  have h : ∀ p ∈ xs.reverse, Quiet (run M (ys++ys.reverse)) (sep S q cs) u p := by
    intro p hp
    have hx := List.mem_reverse.mp hp
    exact keep_list (fun t ht => pr p hx t (sub t ht)) (silent p hx) front
  rw [ParityPeelPass.append]
  exact (old_pass nn
    (fun p hp => s p (List.mem_append.mpr (.inl (List.mem_reverse.mp hp))))
    (fun p hp => eq p (List.mem_append.mpr (.inl (List.mem_reverse.mp hp))))
    g (List.pairwise_reverse.mpr ord) h tight).trans f

#print axioms keep
#print axioms boundary
#print axioms keep_list
#print axioms old_fix
#print axioms old_pass
#print axioms barrier
#print axioms new_fix
#print axioms new_pass
#print axioms legal_head
#print axioms program_stable
end ParityShieldPass
