import BoardDoorMate

/-! Restricting a unique rectangular matching to an involution-closed
visible panel is exact. The outside rectangle need not itself be solved. -/
namespace PortChart.Exit.Doorway
open Lean.Grind ParityNonzero
variable {F : Type} [Field F] {A B : Nat → Nat → F} {R C r c : List Nat} {m n : Nat → Nat}

theorem change (o : Only A R C m)
    (eq : ∀ i ∈ R, ∀ j ∈ C, B i j = A i j)
    (fn : ∀ i ∈ R++C, n i = m i) : Only B R C n := by
  constructor
  · constructor
    · intro i hi
      obtain ⟨a,b,d⟩ := o.1.row i hi
      rw [fn i (List.mem_append.mpr (.inl hi)),fn _ (List.mem_append.mpr (.inr a)),
          eq _ hi _ a]
      exact ⟨a,b,d⟩
    · intro i hi
      obtain ⟨a,b⟩ := o.1.col i hi
      rw [fn i (List.mem_append.mpr (.inr hi)),fn _ (List.mem_append.mpr (.inl a))]
      exact ⟨a,b⟩
  · intro f hf i hi
    rw [fn _ (List.mem_append.mpr (.inl hi))]
    refine o.2 f ⟨?_,hf.col⟩ i hi
    intro j hj
    obtain ⟨z,t,v⟩ := hf.row j hj
    rw [← eq _ hj _ z]
    exact ⟨z,t,v⟩

theorem inside (o : Only A R C m) (nd : (R++C).Nodup)
    (rs : r ⊆ R) (cs : c ⊆ C)
    (closed : ∀ i ∈ r++c, m i ∈ r++c) : Only A r c m := by
  have split := (List.nodup_append.mp nd).2.2
  have row : ∀ i ∈ r, m i ∈ c := by
    intro i hi
    exact (List.mem_append.mp (closed i (List.mem_append.mpr (.inl hi)))).resolve_left
      (fun z => split _ (rs z) _ (o.1.row _ (rs hi)).1 rfl)
  have col : ∀ i ∈ c, m i ∈ r := by
    intro i hi
    exact (List.mem_append.mp (closed i (List.mem_append.mpr (.inr hi)))).resolve_right
      (fun z => split _ (o.1.col _ (cs hi)).1 _ (cs z) rfl)
  refine ⟨⟨fun i hi => ⟨row _ hi,(o.1.row _ (rs hi)).2⟩,
    fun i hi => ⟨col _ hi,(o.1.col _ (cs hi)).2⟩⟩,?_⟩
  intro f hf i hi
  let g := fun j => if j∈r++c then f j else m j
  have gi : ∀ j ∈ r++c, g j = f j := fun j hj => ite_eq_left hj
  have go : ∀ j, j ∉ r++c → g j = m j := fun j hj => ite_eq_right hj
  have other : ∀ j, j ∉ r++c → m (m j)=j → m j ∉ r++c := by
    intro j no inv bad
    exact no (inv ▸ closed _ bad)
  rw [← gi _ (List.mem_append.mpr (.inl hi))]
  refine o.2 g ?_ _ (rs hi)
  constructor
  · intro j hj
    by_cases e : j ∈ r++c
    · have hj' := (List.mem_append.mp e).resolve_right (fun z => split _ hj _ (cs z) rfl)
      obtain ⟨p,q,t⟩ := hf.row j hj'
      rw [gi _ e,gi _ (List.mem_append.mpr (.inr p))]
      exact ⟨cs p,q,t⟩
    · have p := o.1.row _ hj
      rw [go _ e,go _ (other _ e p.2.1)]
      exact p
  · intro j hj
    by_cases e : j ∈ r++c
    · have hj' := (List.mem_append.mp e).resolve_left (fun z => split _ (rs z) _ hj rfl)
      obtain ⟨p,q⟩ := hf.col j hj'
      rw [gi _ e,gi _ (List.mem_append.mpr (.inl p))]
      exact ⟨rs p,q⟩
    · have p := o.1.col _ hj
      rw [go _ e,go _ (other _ e p.2)]
      exact p

#print axioms change
#print axioms inside

end PortChart.Exit.Doorway
