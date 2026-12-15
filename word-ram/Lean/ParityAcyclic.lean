import ParityNonzero

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
In the support graph contract every selected matching edge to its row.
From a unique matching, derive the existence of a sink on every nonempty
subset. This will also handle a simultaneous expansion of all crossings.
-/
namespace ParityAcyclic
open Lean.Grind ParityNonzero
variable {V F : Type} {T S R C : List V} {x y : V} {f m : V → V}

theorem inj (nd : (T.map f).Nodup) (hx : x ∈ T) (hy : y ∈ T) (e : f x = f y) : x = y := by
  induction T with
  | nil => contradiction
  | cons h t ih =>
    obtain ⟨ne,nt⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hx with ex|hx <;> rcases List.mem_cons.mp hy with ey|hy
    · exact ex.trans ey.symm
    · subst x; exact False.elim (ne (List.mem_map.mpr ⟨_,hy,e.symm⟩))
    · subst y; exact False.elim (ne (List.mem_map.mpr ⟨_,hx,e⟩))
    · exact ih nt hx hy

variable [DecidableEq V]

theorem full (nd : T.Nodup) (inc : T ⊆ S) (le : S.length ≤ T.length) :
    S.Perm T := by
  induction T generalizing S with
  | nil =>
    have he : S = [] := List.length_eq_zero_iff.mp (by simpa using le)
    rw [he]
  | cons i t ih =>
    have hi := inc List.mem_cons_self
    obtain ⟨no,d⟩ := List.nodup_cons.mp nd
    have hm : t ⊆ S.erase i := by
      intro j hj
      have e : j ≠ i := fun e => no (e ▸ hj)
      have a := (List.perm_cons_erase hi).mem_iff.mp (inc (List.mem_cons_of_mem _ hj))
      exact (List.mem_cons.mp a).resolve_left e
    refine (List.perm_cons_erase hi).trans (List.Perm.cons _ (ih d hm ?_))
    rw [List.length_erase_of_mem hi]; rw [List.length_cons] at le; omega

/-- A nonempty invariant finite set contains a nonempty part on which
the chosen successor map acts as a permutation. -/
theorem core (nd : S.Nodup) (inh : ∃ i, i ∈ S) (step : ∀ i ∈ S, f i ∈ S) :
    ∃ T, T ⊆ S ∧ T.Nodup ∧ (∃ i, i ∈ T) ∧ (T.map f).Perm T := by
  generalize eq : S.length = n
  induction n using Nat.strongRecOn generalizing S with
  | ind n ih =>
    by_cases ok : ∀ i ∈ S, i ∈ S.map f
    · exact ⟨S,fun _ h => h,nd,inh,full nd (fun _ h => ok _ h) (by simp)⟩
    obtain ⟨x,hx⟩ := Classical.not_forall.mp ok
    obtain ⟨hx,miss⟩ := Classical.not_imp.mp hx
    have stays (i : V) (hi : i ∈ S) : f i ∈ S.erase x :=
      nd.mem_erase_iff.mpr ⟨fun e => miss (List.mem_map.mpr ⟨i,hi,e⟩),step i hi⟩
    have lt : (S.erase x).length < n := by
      rw [List.length_erase_of_mem hx]
      have := List.length_pos_of_mem hx
      omega
    obtain ⟨T,sub,ht⟩ := ih _ lt (nd.erase x) ⟨_,stays x hx⟩
      (fun i hi => stays i (List.mem_of_mem_erase hi)) rfl
    exact ⟨T,fun _ h => List.mem_of_mem_erase (sub h),ht⟩

theorem invert (nd : T.Nodup) (perm : (T.map f).Perm T) :
    ∃ g : V → V, (∀ i ∈ T, g i ∈ T ∧ f (g i) = i) ∧ ∀ i ∈ T, g (f i) = i := by
  have pre : ∀ i, ∃ j, i ∈ T → j ∈ T ∧ f j = i := by
    intro i
    by_cases h : i ∈ T
    · obtain ⟨j,hj,e⟩ := List.mem_map.mp (perm.mem_iff.mpr h)
      exact ⟨j, fun _ => ⟨hj,e⟩⟩
    · exact ⟨i,fun hi => False.elim (h hi)⟩
  let g := fun i => Classical.choose (pre i)
  have good : ∀ i ∈ T, g i ∈ T ∧ f (g i) = i := fun i hi => Classical.choose_spec (pre i) hi
  refine ⟨g,good,?_⟩
  intro i hi
  have ⟨hg,e⟩ := good (f i) (perm.mem_iff.mp (List.mem_map.mpr ⟨i,hi,rfl⟩))
  exact inj (perm.nodup_iff.mpr nd) hg hi e

variable [Field F] {A : V → V → F}

theorem rotate (d : (R++C).Nodup) (o : Only A R C m)
    (sub : T ⊆ R) (nd : T.Nodup) (perm : (T.map f).Perm T)
    (use : ∀ i ∈ T, A i (m (f i)) ≠ 0) : ∀ i ∈ T, f i = i := by
  obtain ⟨g,inv,right⟩ := invert nd perm
  let b := fun i => if i ∈ T then f i else i
  let c := fun i => if i ∈ T then g i else i
  have fwd (i : V) (hi : i ∈ R) : b i ∈ R ∧ c (b i) = i ∧ A i (m (b i)) ≠ 0 := by
    by_cases h : i ∈ T
    · have l := perm.mem_iff.mp (List.mem_map.mpr ⟨i,h,rfl⟩)
      simp only [b,c,if_pos h,if_pos l]
      exact ⟨sub l,right i h,use i h⟩
    · simp only [b,c,if_neg h]
      exact ⟨hi,True.intro,(o.1.row _ hi).2.2⟩
  have rev (i : V) (hi : i ∈ R) : c i ∈ R ∧ b (c i) = i := by
    by_cases h : i ∈ T
    · have ⟨l,e⟩ := inv i h
      simp only [b,c,if_pos h,if_pos l]
      exact ⟨sub l,e⟩
    · simp only [b,c,if_neg h]
      exact ⟨hi,True.intro⟩
  let n := fun i => if i ∈ R then m (b i) else c (m i)
  have cross := (List.nodup_append.mp d).2.2
  have off : ∀ i ∈ C, i ∉ R := fun i hi h => cross i h i hi rfl
  have p : Pair A R C n := by
    constructor
    · intro i hi
      have ⟨l,e,a⟩ := fwd i hi
      have ⟨l',e',_⟩ := o.1.row _ l
      simp only [n,if_pos hi,if_neg (off _ l'),e']
      exact ⟨l',e,a⟩
    · intro i hi
      have ⟨l,e⟩ := o.1.col _ hi
      have ⟨l',e'⟩ := rev _ l
      simp only [n,if_neg (off _ hi),if_pos l',e']
      exact ⟨l',e⟩
  intro i hi
  have l := sub hi
  have h := o.2 n p i l
  simp only [n,if_pos l] at h
  have e := (o.1.row _ (fwd _ l).1).2.1.symm.trans
    ((congrArg m h).trans (o.1.row _ l).2.1)
  simpa only [b,if_pos hi] using e

theorem sink (d : (R++C).Nodup) (o : Only A R C m)
    (sub : S ⊆ R) (nd : S.Nodup) (pos : ∃ i, i ∈ S) :
    ∃ i ∈ S, ∀ j ∈ S, A i (m j) ≠ 0 → j = i := by
  apply Classical.byContradiction
  intro h
  have choose : ∀ i, ∃ j, i ∈ S → j ∈ S ∧ A i (m j) ≠ 0 ∧ j ≠ i := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨j,hj⟩ := Classical.not_forall.mp (fun u => h ⟨i,hi,u⟩)
      obtain ⟨hj,t⟩ := Classical.not_imp.mp hj
      exact ⟨j,fun _ => ⟨hj,Classical.not_imp.mp t⟩⟩
    · exact ⟨i,fun l => False.elim (hi l)⟩
  let f := fun i => Classical.choose (choose i)
  have e : ∀ i ∈ S, f i ∈ S ∧ A i (m (f i)) ≠ 0 ∧ f i ≠ i :=
    fun i hi => Classical.choose_spec (choose i) hi
  obtain ⟨T,sub',nd',⟨i,hi⟩,perm⟩ := core nd pos (fun i hi => (e i hi).1)
  exact (e i (sub' hi)).2.2 (rotate d o (fun _ l => sub (sub' l)) nd' perm
    (fun j hj => (e j (sub' hj)).2.1) i hi)

#print axioms inj
#print axioms full
#print axioms core
#print axioms invert
#print axioms rotate
#print axioms sink
end ParityAcyclic
