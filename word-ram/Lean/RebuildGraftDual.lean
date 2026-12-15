import RebuildGraft
/-! Feasibility of the actual masked Graft in either orientation.
The comparison uses the four-point cut inequality and the tight sender
entry. It does not assume that the updated table satisfies DF2. -/
namespace RebuildGraftDual
open Lean.Grind ParityBud ParityConnectGate RebuildGeometry RebuildMove
  RebuildPrices RebuildLive RebuildGraft

structure Coherent (w : World) (cs : List Nat) : Prop where
  lam : Laminar w.S cs
  other : ∀ k ∈ w.keys, ∀ j ∈ cs, j ≠ k → w.S j (w.t k).1 = w.S j (w.t k).2

variable {w : World} {cs : List Nat} {i j k t r b : Nat}

theorem aligned (c : Coherent w cs) (hk : k ∈ w.keys) (m : k ∈ cs)
    (out : w.S k r = false) (inside : w.S k j = true) (ht : t ∈ cs) :
    w.S t r = w.S t (bud w k) ∨ w.S t (bud w k) = w.S t j := by
  by_cases same : t = k
  · subst t; exact .inl (out.trans (sides hk).2.symm)
  have eq : w.S t (bud w k) = w.S t (tip w k) := by
    have same' := c.other _ hk _ ht same
    unfold bud tip
    split
    · exact same'.symm
    exact same'
  rcases c.lam _ ht _ m with low|high|apart
  · have a : w.S t r ≠ true := fun h => Bool.false_ne_true (out.symm.trans (low _ h))
    have d : w.S t (bud w k) ≠ true := fun h =>
      Bool.false_ne_true ((sides hk).2.symm.trans (low _ h))
    exact .inl (by grind)
  · exact .inr (eq.trans ((high _ (sides hk).1).trans (high _ inside).symm))
  have d : w.S t (tip w k) ≠ true := fun h =>
    Bool.false_ne_true ((apart _ h).symm.trans (sides hk).1)
  have a : w.S t j ≠ true := fun h => Bool.false_ne_true ((apart _ h).symm.trans inside)
  exact .inr (by grind)

variable {P : Type} [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P]

theorem four {q : Nat → P} (i : Nat)
    (nn : ∀ t ∈ cs, 0 ≤ q t)
    (side : ∀ t ∈ cs, w.S t r = w.S t b ∨ w.S t b = w.S t j) :
    sep w.S q cs i j + sep w.S q cs r b ≤ sep w.S q cs i b + sep w.S q cs r j := by
  induction cs with
  | nil => simp [sep]
  | cons t ts ih =>
    have z := nn _ List.mem_cons_self
    have h := side _ List.mem_cons_self
    have small := ih (fun _ m => nn _ (List.mem_cons_of_mem _ m))
      (fun _ m => side _ (List.mem_cons_of_mem _ m))
    rw [sep,sep,sep,sep]
    rcases h with eq|eq
    · rw [eq]
      split <;> split <;> split <;> split <;> grind
    rw [eq]; grind

variable {F : Type} [Field F] {A : Nat → Nat → F} {p : Prices P}

omit [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem changed (diff : schur A r b i j ≠ A i j) : A i b ≠ 0 ∧ A r j ≠ 0 := by
  unfold schur at diff
  rw [Field.div_eq_mul_inv] at diff
  constructor <;> intro e <;> rw [e] at diff <;> grind

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem transpose (v : Feasible w cs A p) : Feasible w cs (ParityProjection.turn A) p := by
  refine ⟨v.labels,v.nd,fun _ _ h => (v.support _ _ h).symm,v.nonneg,?_,v.paid⟩
  intro i j nz
  have a := v.dual j i nz
  rw [ParityTight.sep_symm w.S p.q cs i j,AddCommMonoid.add_comm (p.a i)]
  exact a

theorem column (v : Feasible w cs A p) (c : Coherent w cs) (hk : k ∈ w.keys)
    (out : w.S k r = false) (tie : sep w.S p.q cs r (bud w k) = p.a r + p.a (bud w k)) :
    Feasible w cs (repair A r (bud w k) (w.S k)) p := by
  have origin (i j) (diff : repair A r (bud w k) (w.S k) i j ≠ A i j) :
      w.S k j = true ∧ A i (bud w k) ≠ 0 ∧ A r j ≠ 0 := by
    rw [repair] at diff
    split at diff
    · exact ⟨by assumption,changed diff⟩
    exact False.elim (diff rfl)
  refine ⟨v.labels,v.nd,?_,v.nonneg,?_,v.paid⟩
  · intro i j nz
    by_cases e : repair A r (bud w k) (w.S k) i j = A i j
    · exact v.support i j (e ▸ nz)
    obtain ⟨_,x,y⟩ := origin i j e
    exact ⟨(v.support _ _ x).1,(v.support _ _ y).2⟩
  intro i j nz
  by_cases e : repair A r (bud w k) (w.S k) i j = A i j
  · exact v.dual i j (e ▸ nz)
  obtain ⟨inside,x,y⟩ := origin i j e
  have m := four (w:=w) i v.nonneg (fun _ h => aligned c hk (v.labels hk) out inside h)
  have a := v.dual _ _ x
  have d := v.dual _ _ y
  grind

variable {s : State F P}

theorem graftValid (v : Feasible s.w s.cs s.M s.p) (c : Coherent s.w s.cs) (hk : k ∈ s.w.keys)
    (out : s.w.S k r = false) (tie : sep s.w.S s.p.q s.cs r (bud s.w k) =
      s.p.a r + s.p.a (bud s.w k)) :
    Feasible (graft s k r).w (graft s k r).cs (graft s k r).M (graft s k r).p := by
  unfold graft
  dsimp only
  split
  · exact column v c hk out tie
  exact transpose (column (transpose v) c hk out tie)

#print axioms aligned
#print axioms four
#print axioms changed
#print axioms transpose
#print axioms column
#print axioms graftValid

end RebuildGraftDual
