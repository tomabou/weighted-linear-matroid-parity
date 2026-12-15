import ParityLocalPivot

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
The weighted-pivot selector returns exactly the first *strictly*
overspending tie. The second component counts weighted pivots evaluated.
'Lanes' uses explicit lists as semantics for active subintervals.
-/
namespace ParityLocalSelect
open ParityLocalCut ParityLocalPivot
variable {P : Type} [LE P] [Std.IsLinearOrder P] [DecidableLE P]
  {rs : Lanes P} {xs : Debits P} {b : Nat}

def eligible (xs : Debits P) (b : Nat) (rs : Lanes P) (z : P) :=
  z ∈ rs.flatten.map Prod.fst ∧ b < due xs (some z)

theorem below_spec (t z : P) :
    eligible xs b (keep (below t) rs) z ↔ eligible xs b rs z ∧ ¬ t ≤ z := by
  simp only [eligible,keep_flat,List.mem_map,List.mem_filter,below,Bool.not_eq_true',
    decide_eq_false_iff_not]
  grind

theorem above_spec (t z : P) :
    eligible xs b (keep (above t) rs) z ↔ eligible xs b rs z ∧ ¬ z ≤ t := by
  simp only [eligible,keep_flat,List.mem_map,List.mem_filter,above,Bool.not_eq_true',
    decide_eq_false_iff_not]
  grind

def backup (t : P) (y : Option P) := match y with
  | none => some t
  | some x => some x

theorem over {t : P} {y : Option P} (h : eligible xs b rs t)
    (a : Best (eligible xs b (keep (below t) rs)) y) :
    Best (eligible xs b rs) (backup t y) := by
  cases y with
  | none =>
    refine ⟨fun x hx => (Option.some.inj hx) ▸ h,?_⟩
    intro z hz
    refine ⟨t,rfl,?_⟩
    by_cases e : t ≤ z
    · exact e
    obtain ⟨_,he,_⟩ := a.2 z ((below_spec _ _).mpr ⟨hz,e⟩)
    contradiction
  | some x =>
    obtain ⟨hu,hl⟩ := (below_spec _ _).mp (a.1 x rfl)
    refine ⟨fun z hz => (Option.some.inj hz) ▸ hu,?_⟩
    intro z hz
    by_cases e : t ≤ z
    · exact ⟨x,rfl,by grind⟩
    · exact a.2 z ((below_spec _ _).mpr ⟨hz,e⟩)

theorem under {t : P} {y : Option P} (h : ¬ b < due xs (some t))
    (a : Best (eligible xs b (keep (above t) rs)) y) : Best (eligible xs b rs) y := by
  refine ⟨fun z hz => ((above_spec _ _).mp (a.1 z hz)).1,?_⟩
  intro z hz
  apply a.2
  apply (above_spec _ _).mpr
  refine ⟨hz,?_⟩
  intro le
  have hm : due xs (some z) ≤ due xs (some t) := by
    apply sum_mono
    simp only [upto,decide_eq_true_eq]
    grind
  exact h (Nat.lt_of_lt_of_le hz.2 hm)

def seek (xs : Debits P) (b : Nat) : Nat → Lanes P → Option P × Nat
  | 0,_ => (none,0)
  | k+1,rs =>
    if positions rs = 0 then (none,0)
    else match pivot rs with
      | none => (none,0)
      | some t =>
        if b < due xs (some t) then
          let z := seek xs b k (keep (below t) rs)
          (backup t z.1, z.2+1)
        else
          let z := seek xs b k (keep (above t) rs)
          (z.1,z.2+1)

def logBound (n d : Nat) := 4^d ≤ 3^d * max 1 (4*n)

theorem bump {n m d : Nat} (h : 0 < n) (s : 4*m ≤ 3*n) (ih : logBound m d) :
    logBound n (d+1) := by
  unfold logBound at *
  rw [Nat.pow_succ,Nat.pow_succ]
  apply Nat.le_trans (Nat.mul_le_mul_right 4 ih)
  rw [Nat.mul_assoc,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  omega

theorem seek_correct (xs : Debits P) (b : Nat) (k : Nat)
    (hs : ordered rs) (hk : positions rs ≤ k) :
    Best (eligible xs b rs) (seek xs b k rs).1 ∧ logBound (positions rs) (seek xs b k rs).2 := by
  have empty (ys : Lanes P) (he : positions ys = 0) :
      Best (eligible xs b ys) none ∧ logBound (positions ys) 0 := by
    have : ys.flatten = [] := List.length_eq_zero_iff.mp he
    simp [eligible,this,Best,he,logBound]
  induction k generalizing rs with
  | zero => exact empty _ (by omega)
  | succ k ih =>
    rw [seek]
    split
    · exact empty _ (by assumption)
    · rename_i hn
      obtain ⟨t,ht,he,hl,hr⟩ := shrink hs (by omega)
      rw [he]
      dsimp only
      split
      · rename_i h
        have step := ih (keep_sorted hs (below t)) (by omega)
        exact ⟨over ⟨ht,h⟩ step.1,bump (by omega) hl step.2⟩
      · rename_i h
        have step := ih (keep_sorted hs (above t)) (by omega)
        exact ⟨under h step.1,bump (by omega) hr step.2⟩

def firstOver (rs : Lanes P) (b : Nat) := seek rs.flatten b (positions rs) rs

theorem firstOver_eq (hs : ordered rs) (b : Nat) :
    (firstOver rs b).1 = cut rs.flatten b ∧ logBound (positions rs) (firstOver rs b).2 := by
  have z := seek_correct rs.flatten b (positions rs) hs (Nat.le_refl _)
  exact ⟨best_unique z.1 (cut_spec rs.flatten b),z.2⟩

#print axioms below_spec
#print axioms above_spec
#print axioms over
#print axioms under
#print axioms bump
#print axioms seek_correct
#print axioms firstOver_eq
end ParityLocalSelect
