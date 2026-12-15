import ParityInstall
import ParityTight

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Assign new signed prices to all gate pairs using their original sources. -/
namespace ParityGateH
open Lean.Grind ParityPeelPass ParityInstall
variable {V P : Type} [DecidableEq V] [IntModule P] {X Y : List V} {ys : List (Gate V)}

def Rule (Q : V → V → P) (h : V → P) (a : Tags V) (m : V → V) (p : Gate V) :=
  h p.row = Q (a.src p.row) p.row - h (a.src p.row) ∧
    h p.col = Q p.col (m (a.src p.row)) - h (m (a.src p.row))

theorem extend (Q : V → V → P) (h₀ : V → P) (a : Tags V) (m : V → V)
    (ord : ys.Pairwise Before) (away : ∀ p ∈ ys, ∀ q ∈ ys, p.row ≠ q.col)
    (fresh : ∀ p ∈ ys, p.row ∉ X++Y ∧ p.col ∉ X++Y)
    (used : ∀ p ∈ ys, a.src p.row ∈ X ∧ m (a.src p.row) ∈ Y) :
    ∃ h : V → P, (∀ i ∈ X++Y, h i = h₀ i) ∧ ∀ p ∈ ys, Rule Q h a m p := by
  induction ys with
  | nil => exact ⟨h₀,fun _ _ => rfl,by simp⟩
  | cons p ps ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    obtain ⟨g,keep,prev⟩ := ih tail
      (fun u hu v hv => away u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))
      (fun u hu => fresh u (List.mem_cons_of_mem _ hu))
      (fun u hu => used u (List.mem_cons_of_mem _ hu))
    let h := fun i => if i = p.row then Q (a.src p.row) p.row - g (a.src p.row)
      else if i = p.col then Q p.col (m (a.src p.row)) - g (m (a.src p.row)) else g i
    have old : ∀ i ∈ X++Y, h i = g i := by
      intro i hi
      obtain ⟨nr,nc⟩ := fresh p List.mem_cons_self
      have r : i ≠ p.row := fun e => nr (e ▸ hi)
      have c : i ≠ p.col := fun e => nc (e ▸ hi)
      exact (if_neg r).trans (if_neg c)
    refine ⟨h,fun i hi => (old i hi).trans (keep i hi),?_⟩
    intro q hq
    obtain ⟨src,dst⟩ := used q hq
    unfold Rule
    rw [old _ (List.mem_append.mpr (.inl src)),old _ (List.mem_append.mpr (.inr dst))]
    rcases List.mem_cons.mp hq with e|e
    · subst q
      have ne := away p List.mem_cons_self p List.mem_cons_self
      simp [h,Ne.symm ne]
    · have b := first q e
      have u := away q (List.mem_cons_of_mem _ e) p List.mem_cons_self
      have v := away p List.mem_cons_self q (List.mem_cons_of_mem _ e)
      simp only [h,if_neg b.row,if_neg u,if_neg (Ne.symm v),if_neg b.col]
      exact prev q e

#print axioms extend
end ParityGateH
