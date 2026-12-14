import ParityShieldPass
/-! Stability of every tight cell of an arbitrary legal peel
once its input satisfies only the pointwise boundary inequalities. -/
namespace PortChart.Boundary
open Lean.Grind ParityPeelPass ParityPeelMixed ParityBud ParityFixDual ParityShieldPass
variable {V F P K : Type} [Field F] [IntModule P]
  {p t : Gate V} {M : V → V → F} {Q : V → V → P} {u : V → P}
  {ps xs ys : List (Gate V)} {i j : V}
variable [DecidableEq V] [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {S : K → V → Bool} {cs : List K} {q : K → P}

def NoLeak (M : V → V → F) (Q : V → V → P) (u : V → P) (p : Gate V) :=
    (∀ i, useR p i → Q i p.col = -u i + u p.col → M i p.col = 0) ∧
    (∀ j, useC p j → Q p.row j = -u p.row + u j → M p.row j = 0)

theorem stableStep (nn : ∀ k ∈ cs, 0 ≤ q k) (s : Shape S cs p)
    (eq : sep S q cs p.row p.col = -u p.row + u p.col)
    (ok : Feas M (sep S q cs) u) (hp : Pivot M p) (h : NoLeak M (sep S q cs) u p)
    (tight : sep S q cs i j = -u i + u j) : fix M p i j = M i j := by
  apply Classical.byContradiction
  intro ne
  have x : M i p.col ≠ 0 := fun e => ne (same hp _ _ (.inl e))
  have y : M p.row j ≠ 0 := fun e => ne (same hp _ _ (.inr e))
  have use : useR p i ∨ useC p j := by
    apply Classical.byContradiction
    intro e
    exact ne ((value_fix hp _ _).trans (ite_eq_right e))
  have r := rectangle nn s (Or.imp And.left And.left use)
  have a := ok _ _ x
  have b := ok _ _ y
  rcases use with c|c
  · exact x (h.1 _ c (by grind))
  · exact y (h.2 _ c (by grind))

theorem stableRun (nn : ∀ k ∈ cs, 0 ≤ q k) (s : ∀ p ∈ ps, Shape S cs p)
    (eq : ∀ p ∈ ps, sep S q cs p.row p.col = -u p.row + u p.col)
    (ok : Feas M (sep S q cs) u) (go : legal M ps)
    (h : ∀ p ∈ ps, NoLeak M (sep S q cs) u p) (tight : sep S q cs i j = -u i + u j) :
    run M ps i j = M i j := by
  induction ps generalizing M with
  | nil => rfl
  | cons p ps ih =>
    have st:=s p List.mem_cons_self
    have pay:=eq p List.mem_cons_self
    have z:=h p List.mem_cons_self
    have a {i j : V} (t : sep S q cs i j = -u i + u j) := stableStep nn st pay ok go.1 z t
    refine (ih (fun _ hp=>s _ (List.mem_cons_of_mem _ hp))
      (fun _ hp=>eq _ (List.mem_cons_of_mem _ hp)) (step nn st pay ok go.1) go.2 ?_).trans (a tight)
    intro t ht
    have c:=h _ (List.mem_cons_of_mem _ ht)
    exact ⟨fun _ use bill=>(a bill).trans (c.1 _ use bill),
      fun _ use bill=>(a bill).trans (c.2 _ use bill)⟩

theorem stableProgram (nn : ∀ k ∈ cs, 0 ≤ q k)
    (s : ∀ p ∈ xs++ys, Shape S cs p)
    (eq : ∀ p ∈ xs++ys, sep S q cs p.row p.col = -u p.row + u p.col)
    (ok : Feas M (sep S q cs) u) (go : legal M (program xs ys))
    (old : ∀ p ∈ xs, Quiet M (sep S q cs) u p)
    (new : ∀ p ∈ ys, NoLeak M (sep S q cs) u p)
    (tight : sep S q cs i j = -u i + u j) :
    run M (program xs ys) i j = M i j := by
  have inc : ∀ p∈program xs ys, p∈xs++ys := by
    intro p hp
    simp only [program,List.mem_append,List.mem_reverse] at *
    grind only
  refine stableRun nn (fun _ m=>s _ (inc _ m)) (fun _ m=>eq _ (inc _ m)) ok go ?_ tight
  intro p m
  rcases List.mem_append.mp (inc _ m) with l|r
  · exact boundary (old p l)
  exact new p r

#print axioms stableStep
#print axioms stableRun
#print axioms stableProgram
end PortChart.Boundary
