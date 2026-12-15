import ParityCopies

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-!
All subfamilies of simultaneous copies preserve regularity. The proof
uses only the old support matching and the actual masks. It needs no
dual variables after inserting the first copy.
-/
namespace ParityConcurrent
open Lean.Grind ParityRank ParityBridge ParityNonzero ParityAcyclic ParityCopies
variable {V F : Type} [Field F] {M : V → V → F} {R C T J : List V} {m : V → V}
  (c : Copies M R C T m) (v : V → F)

def Active (i : V) := v (m i) ≠ 0 ∨ ∃ j ∈ T, c.src j = i ∧ v j ≠ 0
def Bottom (i : V) := ∀ k ∈ R, Active c v k → M i (m k) ≠ 0 → k = i

variable {c v} {i j : V}
theorem base_only (p : Pair M R C m) (b : Bottom c v i)
    (k : V) (hk : k ∈ C) (ne : v k ≠ 0) (nz : M i k ≠ 0) : k = m i := by
  obtain ⟨r,e⟩ := p.col k hk
  have same := b _ r (.inl (by rwa [e])) (by rwa [e])
  exact e.symm.trans (congrArg m same)

theorem copy_only (hi : i ∈ R) (b : Bottom c v i)
    (k : V) (hk : k ∈ T) (ne : v k ≠ 0) (nz : M i k ≠ 0) : c.src k = i := by
  rw [c.colCopy i hi k hk] at nz
  exact b _ (c.start k hk) (.inr ⟨k,hk,rfl,ne⟩) (by intro e; simp [e] at nz)

theorem old_equal (p : Pair M R C m) (b : Bottom c v i) (hj : j ∈ T) (e : c.src j = i)
    (k : V) (hk : k ∈ C) (ne : v k ≠ 0) : M i k = M (c.row j) k := by
  rw [c.rowCopy j hj k hk,e]
  by_cases h : M i k = 0
  · simp [h]
  · rw [base_only p b k hk ne h,←e,(c.crosses j hj).2]
    rfl

theorem new_equal (p : Pair M R C m) (hi : i ∈ R) (b : Bottom c v i)
    (hj : j ∈ T) (e : c.src j = i)
    (least : ∀ k ∈ T, c.src k = i → v k ≠ 0 → leSide c.U j k)
    (k : V) (hk : k ∈ T) (ne : v k ≠ 0) (diff : j ≠ k) : M i k = M (c.row j) k := by
  by_cases h : c.src k = i
  · rw [earlier c p _ _ hj hk diff (e.trans h.symm) (least k hk h ne),e]
  · have h₁ : M i k = 0 := Classical.byContradiction (fun t => h (copy_only hi b k hk ne t))
    have h₂ : M (c.row j) k = 0 := by
      apply Classical.byContradiction; intro t
      have a := inherited c p _ _ hj hk t
      rw [e] at a
      exact h (b _ (c.start k hk) (.inr ⟨k,hk,rfl,ne⟩) a)
    rw [h₁,h₂]

variable [DecidableEq V]
theorem contradict (p : Pair M R C m) (dc : (C++T).Nodup) (rows : ∀ j ∈ T, c.row j ∈ J)
    (kernel : ∀ x ∈ R++J, dot M (C++T) v x = 0)
    (hi : i ∈ R) (a : Active c v i) (b : Bottom c v i) : False := by
  have row := kernel i (List.mem_append.mpr (.inl hi))
  obtain ⟨hm,_,nz⟩ := p.row _ hi
  by_cases ha : ∃ j ∈ T, c.src j = i ∧ v j ≠ 0
  · classical
    let L := T.filter (fun j => decide (c.src j = i ∧ v j ≠ 0))
    have mem (j : V) : j ∈ L ↔ j ∈ T ∧ c.src j = i ∧ v j ≠ 0 := by simp [L]
    obtain ⟨j,hj,least⟩ := smallest c.U L
      (by obtain ⟨j,hj⟩ := ha; exact ⟨j,(mem j).mpr hj⟩)
      (fun k hk l hl => c.comparable _ ((mem k).mp hk).1 _ ((mem l).mp hl).1
        (((mem k).mp hk).2.1.trans ((mem l).mp hl).2.1.symm))
    obtain ⟨jt,e,n⟩ := (mem j).mp hj
    have eq := row.trans (kernel (c.row j) (List.mem_append.mpr (.inr (rows _ jt)))).symm
    have f := ParityCopies.isolate _ dc j (List.mem_append.mpr (.inr jt))
      (fun k => M i k * v k) (fun k => M (c.row j) k * v k) eq (by
        intro k hk diff
        try dsimp only
        by_cases zero : v k = 0
        · rw [zero]; grind
        · congr 1
          rcases List.mem_append.mp hk with hk|hk
          · exact old_equal p b jt e k hk zero
          · exact new_equal p hi b jt e (fun k kt h w => least k ((mem k).mpr ⟨kt,h,w⟩))
              k hk zero diff)
    try dsimp only at f
    rw [c.zero j jt,←e,original c j jt,e] at f
    try dsimp only at f
    have := Field.mul_inv_cancel n
    grind
  · have n := a.resolve_right ha
    have eq : lin (C++T) (fun k => M i k * v k) = lin (C++T) (fun _ => (0:F)) :=
      row.trans (zero_lin _ _ (by intros; rfl)).symm
    have f := ParityCopies.isolate _ dc (m i) (List.mem_append.mpr (.inl hm))
      (fun k => M i k * v k) (fun _ => (0:F)) eq (by
        intro k hk diff
        try dsimp only
        by_cases h : v k = 0
        · rw [h]; grind
        by_cases z : M i k = 0
        · rw [z]; grind
        rcases List.mem_append.mp hk with hk|hk
        · exact False.elim (diff (base_only p b k hk h z).symm)
        · exact False.elim (ha ⟨k,hk,copy_only hi b k hk h z,h⟩))
    try dsimp only at f
    have := Field.mul_inv_cancel n
    grind

variable (c)
include c in
theorem free (d : (R++C).Nodup) (o : Only M R C m)
    (dc : (C++T).Nodup) (rows : ∀ j ∈ T, c.row j ∈ J) : Free M (R++J) (C++T) := by
  classical
  intro v kernel k hk
  apply Classical.byContradiction; intro nz
  let S := R.filter (fun i => decide (Active c v i))
  have mem (i : V) : i ∈ S ↔ i ∈ R ∧ Active c v i := by simp [S]
  have pos : ∃ i, i ∈ S := by
    rcases List.mem_append.mp hk with h|h
    · obtain ⟨r,e⟩ := o.1.col k h
      exact ⟨m k,(mem _).mpr ⟨r,.inl (by rwa [e])⟩⟩
    · exact ⟨_,(mem _).mpr ⟨c.start k h,.inr ⟨k,h,rfl,nz⟩⟩⟩
  have nd : S.Nodup := (List.nodup_append.mp d).1.sublist List.filter_sublist
  obtain ⟨i,hi,b⟩ := sink d o (S:=S) (fun j hj => ((mem j).mp hj).1) nd pos
  obtain ⟨r,a⟩ := (mem i).mp hi
  exact contradict o.1 dc rows kernel r a (fun l hl al => b l ((mem _).mpr ⟨hl,al⟩))

include c in
theorem every (d : (R++C).Nodup) (o : Only M R C m)
    (S : List V) (sub : S ⊆ T) (dc : (C++S).Nodup) (rows : J.Perm (S.map c.row)) :
    (R++J).length = (C++S).length ∧ Free M (R++J) (C++S) := by
  have size := (regular d o).1
  constructor
  · rw [List.length_append,List.length_append,size,rows.length_eq,List.length_map]
  · exact free (ParityCopies.restrict c S sub) d o dc
      (fun j hj => rows.mem_iff.mpr (List.mem_map.mpr ⟨j,hj,rfl⟩))

#print axioms base_only
#print axioms copy_only
#print axioms old_equal
#print axioms new_equal
#print axioms contradict
#print axioms free
#print axioms every
end ParityConcurrent
