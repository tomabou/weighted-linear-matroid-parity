import PortPivotTime

/-! A general executable tight-cell pivot on a represented rectangular chart.
It preserves the labelled basis, every column equation, and all inequalities.
No square rank or generic-position hypotheses are used. -/
set_option linter.deprecated false

namespace PortPivot
open Lean.Grind ParityBridge ParityRank ParityInit ParityPeelMixed

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P R : Type} [Field F] [DecidableEq R]
variable {A : R → R → F} {rs xs : List R} {q : Table R F} {i j k l r : R}

def prior (q : Table R F) (i l k : R) :=
  if l=i then (if i=k then (1:F) else 0) else q.M k l

def ratio (q : Table R F) (i j l : R) := prior q i l i / q.M i j

def exchange (q : Table R F) (i j k l : R) :=
  if k=j then ratio q i j l else prior q i l k - ratio q i j l * q.M k j

def pivot (q : Table R F) (i j : R) : Table R F :=
  let B := j :: q.B.erase i
  let N := i :: q.N.erase j
  ⟨B,N,pad B N (exchange q i j)⟩

theorem pivot_at (b : k ∈ (pivot q i j).B) (n : l ∈ (pivot q i j).N) :
    (pivot q i j).M k l = exchange q i j k l := if_pos ⟨b,n⟩

theorem pivot_panel (h : (pivot q i j).M k l ≠ 0) :
    k ∈ (pivot q i j).B ∧ l ∈ (pivot q i j).N :=
  Classical.byContradiction (fun z => h (if_neg z))

theorem ratio_eq (h : q.M i j ≠ 0) (l : R) :
    ratio q i j l * q.M i j = prior q i l i := by
  rw [ratio,Field.div_eq_mul_inv]
  have := Field.mul_inv_cancel h
  grind

theorem pivot_part (hi : i ∈ q.B) (hj : j ∈ q.N) :
    (q.B ++ q.N).Perm ((pivot q i j).B ++ (pivot q i j).N) := by
  have a := (List.perm_cons_erase hi).append (List.perm_cons_erase hj)
  refine a.trans ?_
  change (i::(q.B.erase i ++ j::q.N.erase j)).Perm (j::(q.B.erase i ++ i::q.N.erase j))
  exact (List.perm_middle.cons i).trans
    ((List.Perm.swap _ _ _).trans (List.perm_middle.symm.cons j))

theorem pivot_solve (hi : i ∈ q.B) (hj : j ∉ q.B) (h : q.M i j ≠ 0)
    (old : mv A q.B (prior q i l) r = A r l)
    (enter : mv A q.B (fun z => q.M z j) r = A r j) :
    mv A (pivot q i j).B (fun z => exchange q i j z l) r = A r l := by
  have exp (f : R → F) :
      mv A q.B f r = A r i * f i + dot A (q.B.erase i) f r :=
    lin_perm _ (List.perm_cons_erase hi)
  rw [exp] at old enter
  change dot A (j :: q.B.erase i) (fun z => exchange q i j z l) r = _
  rw [dot_cons,exchange,if_pos rfl]
  have split : dot A (q.B.erase i) (fun z => exchange q i j z l) r =
      dot A (q.B.erase i) (fun z => 1 * prior q i l z - ratio q i j l * q.M z j) r := by
    apply dot_congr
    intro z hz
    have ne : z ≠ j := by
      intro e
      exact hj (e ▸ List.mem_of_mem_erase hz)
    rw [exchange,if_neg ne]
    grind
  rw [split,dot_sub A r (q.B.erase i) (prior q i l) (fun z => q.M z j) 1 (ratio q i j l)]
  have e := ratio_eq h l
  grind

variable [LE P] {c : R → P}

theorem prior_solve (v : Valid A rs xs c q) (hi : i ∈ q.B)
    (hr : r ∈ rs) (hl : l ∈ (pivot q i j).N) :
    mv A q.B (prior q i l) r = A r l := by
  by_cases e : l=i
  · subst l
    have z := ParityCheck.pick q.B (A r) i hi v.basis.2.1
    refine Eq.trans ?_ z
    apply congr_lin
    intro k _
    rw [prior,if_pos rfl]
    grind
  · have nl := List.mem_of_mem_erase ((List.mem_cons.mp hl).resolve_left e)
    refine Eq.trans ?_ (relation v r hr l nl)
    exact mv_congr _ _ _ (fun _ _ => if_neg e)

variable [Std.IsPreorder P]

theorem pivot_df (v : Valid A rs xs c q) (eq : c i = c j)
    (nz : (pivot q i j).M k l ≠ 0) : c k ≤ c l := by
  obtain ⟨b,n⟩ := pivot_panel nz
  rw [pivot_at b n,exchange] at nz
  have dir (z : R) (h : prior q i l z ≠ 0) : c z ≤ c l := by
    by_cases e : l=i
    · rw [prior,if_pos e] at h
      have zi : i=z := Classical.byContradiction (fun u => h (if_neg u))
      rw [e,zi]; exact Std.le_refl _
    · rw [prior,if_neg e] at h
      exact v.df2 _ _ h
  have hop (z : ratio q i j l ≠ 0) : c j ≤ c l := by
    rw [←eq]
    apply dir
    intro h
    rw [ratio,h,Field.div_eq_mul_inv] at z
    grind
  split at nz
  · rename_i e
    rw [e]; exact hop nz
  · by_cases f : prior q i l k = 0
    · rw [f] at nz
      have m : q.M k j ≠ 0 := by intro n; rw [n] at nz; grind
      have t : ratio q i j l ≠ 0 := by intro n; rw [n] at nz; grind
      exact Std.IsPreorder.le_trans _ _ _ (v.df2 _ _ m) (hop t)
    · exact dir _ f

theorem valid_pivot (v : Valid A rs xs c q) (nd : xs.Nodup)
    (h : q.M i j ≠ 0) (eq : c i = c j) : Valid A rs xs c (pivot q i j) := by
  obtain ⟨hi,hj⟩ := v.panel i j h
  have no : j ∉ q.B := fun n =>
    (List.nodup_append.mp (v.part.nodup_iff.mp nd)).2.2 _ n _ hj rfl
  have part := v.part.trans (pivot_part hi hj)
  refine ⟨part,⟨?_,(List.nodup_append.mp (part.nodup_iff.mp nd)).1,?_⟩,
    ⟨?_,?_,?_⟩,fun _ _ => pivot_panel,fun _ _ => pivot_df v eq⟩
  · exact (List.perm_cons_erase hi).length_eq.symm.trans v.basis.1
  · exact ParityPivotDual.replace_free v.basis (fun r hr => (relation v r hr j hj).symm) hi h
  · intro _ _ _ no; contradiction
  · intro _ no; contradiction
  · intro r hr l hl
    have m := pivot_solve hi no h (prior_solve v hi hr hl) (relation v r hr j hj)
    refine Eq.trans ?_ m
    apply mv_congr
    intro k hk
    change (pivot q i j).M k l - 0 = _
    rw [pivot_at hk hl]
    grind

end PortPivot

