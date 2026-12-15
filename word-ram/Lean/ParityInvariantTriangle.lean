import ParityInvariantPost

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-! Construct the auxiliary basis labels and the two sides of the
post-augmentation witness by explicit filters. -/
namespace ParityInvariantTriangle
open ParityLayout ParityConnectPivot ParityConnectBlock

variable {O T A B U W I F₀ R C V₀ V₁ : List Nat} {s : Nat → Bool}

theorem equal (n : O.Nodup) (m : T.Nodup) (same : ∀ i, i ∈ O ↔ i ∈ T) :
    O.Perm T := by
  apply List.perm_iff_count.mpr
  intro i
  have o := List.nodup_iff_count.mp n i
  have t := List.nodup_iff_count.mp m i
  have a := List.count_pos_iff (a:=i) (l:=O)
  have b := List.count_pos_iff (a:=i) (l:=T)
  rw [same] at a
  grind only

theorem pieces (n : O.Nodup) (d : A.Nodup) (sub : A ⊆ O) :
    O.Perm (O.filter (fun i => decide (i ∉ A)) ++ A) := by
  have z := filter_split O (fun i => decide (i ∉ A))
  apply z.trans
  apply List.Perm.append_left
  refine equal (List.filter_sublist.nodup n) d ?_
  intro i
  simp
  exact fun h => sub h

theorem change (h : Exchange O T A B) (n : O.Nodup) (i : Nat) :
    (i ∈ T ↔ (i ∈ O ∧ i ∉ A) ∨ i ∈ B) ∧ (i ∈ A → i ∈ O) ∧ (i ∈ B → i ∉ O) := by
  obtain ⟨H,q,r⟩ := h.parts
  have dis := (List.nodup_append.mp (q.nodup_iff.mp n)).2.2
  have off : i ∈ H → i ∉ A := fun hi ha => dis _ hi _ ha rfl
  have o := q.mem_iff (a:=i)
  have t := r.mem_iff (a:=i)
  simp only [List.mem_append] at o t
  exact ⟨by grind,fun e => o.mpr (.inr e),h.fresh i⟩

theorem compare (n : O.Nodup) (m : T.Nodup) :
    ∃ X Y, Exchange O T X Y ∧ X ⊆ O ∧ (∀ i ∈ Y, i ∉ O) ∧
      ∀ i, i ∈ X++Y ↔ (i ∈ O ∧ i ∉ T) ∨ (i ∈ T ∧ i ∉ O) := by
  let left := O.filter (fun i => decide (i ∉ T))
  let right := T.filter (fun i => decide (i ∉ O))
  have l := filter_split O (fun i => decide (i ∈ T))
  have r := filter_split T (fun i => decide (i ∈ O))
  have p : (T.filter (fun i => decide (i ∈ O))).Perm (O.filter (fun i => decide (i ∈ T))) := by
    apply equal (List.filter_sublist.nodup m) (List.filter_sublist.nodup n)
    simp [and_comm]
  have fresh : ∀ i ∈ right, i ∉ O := by simp [right]
  refine ⟨left,right,⟨⟨O.filter (fun i => decide (i ∈ T)),?_,?_⟩,fresh⟩, List.filter_sublist.subset, fresh, ?_⟩
  · exact l.trans (List.Perm.append_left _ (equal (List.filter_sublist.nodup n)
      (List.filter_sublist.nodup n) (by simp [left])))
  · exact r.trans (p.append (equal (List.filter_sublist.nodup m)
      (List.filter_sublist.nodup m) (by simp [right])))
  · simp [left,right]

theorem split (s : Nat → Bool) (A : List Nat) :
    ∃ I R, A.Perm (I++R) ∧ Split s I R := by
  refine ⟨_,_,filter_split A s,?_⟩
  simp [Split]

/-- Replace the inside of one exchange by U,W on the old panel.
The two alternative exchange witnesses are generated, not assumed. -/
theorem triangle (first : Exchange O T A B) (n : O.Nodup) (m : T.Nodup)
    (l : A.Perm (I++R)) (r : B.Perm (F₀++C)) (i : Split s I R) (j : Split s F₀ C)
    (nd : (U++W).Nodup) (sub : U ⊆ O) (fresh : ∀ k ∈ W, k ∉ O)
    (inside : ∀ k ∈ U++W, s k = true) :
    ∃ Alt X Y, Exchange O Alt (U++R) (W++C) ∧ Exchange T Alt X Y ∧
      X ⊆ T ∧ (∀ k ∈ Y, k ∉ T) ∧
      ∀ k, k ∈ X++Y ↔ s k = true ∧
        ((k ∈ U++W ∧ k ∉ A++B) ∨ (k ∈ A++B ∧ k ∉ U++W)) := by
  have ab := List.nodup_append.mp (exchangeND first n m)
  have rn := (List.nodup_append.mp (l.nodup_iff.mp ab.1)).2.1
  have cn := (List.nodup_append.mp (r.nodup_iff.mp ab.2.1)).2.1
  have un := (List.nodup_append.mp nd).1
  have wn := (List.nodup_append.mp nd).2.1
  have u : (U++R).Nodup := by
    refine List.nodup_append.mpr ⟨un,rn,?_⟩
    rintro k ku _ kr rfl
    have v := inside _ (List.mem_append_left _ ku)
    have v' := i.2 _ kr
    grind
  have w : (W++C).Nodup := by
    refine List.nodup_append.mpr ⟨wn,cn,?_⟩
    rintro k ku _ kr rfl
    have v := inside _ (List.mem_append_right _ ku)
    have v' := j.2 _ kr
    grind
  have sub' : U++R ⊆ O := by
    intro k hk
    rcases List.mem_append.mp hk with h|h
    · exact sub h
    exact (change first n k).2.1 (l.mem_iff.mpr (List.mem_append_right _ h))
  let Alt := O.filter (fun k => decide (k ∉ U++R)) ++ (W++C)
  have second : Exchange O Alt (U++R) (W++C) := by
    refine ⟨⟨_,pieces n u sub',.refl _⟩,?_⟩
    intro k hk
    rcases List.mem_append.mp hk with h|h
    · exact fresh _ h
    exact first.fresh _ (r.mem_iff.mpr (List.mem_append_right _ h))
  obtain ⟨X,Y,last,x,y,xy⟩ := compare m (nodup second n w)
  refine ⟨Alt,X,Y,second,last,x,y,?_⟩
  intro k
  rw [xy]
  have b := change first n k
  have c := change second n k
  have a' := l.mem_iff (a:=k)
  have b' := r.mem_iff (a:=k)
  have d := i.1 k
  have e := i.2 k
  have f := j.1 k
  have g := j.2 k
  have v := inside k
  simp only [List.mem_append] at b c a' b' v ⊢
  grind only

#print axioms equal
#print axioms pieces
#print axioms change
#print axioms compare
#print axioms split
#print axioms triangle
end ParityInvariantTriangle
