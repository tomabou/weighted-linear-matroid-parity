import ParityFixDual
import ParityOptimal
import ParityTight

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A balanced minor can be supported only on tight edges. Each positive
cut meets every nonzero matching term in at most one crossing edge. -/
namespace ParityShieldTerm
open Lean.Grind ParityBud ParityFixDual ParityOptimal ParityTight
variable {V K F P : Type} [Field F] [IntModule P]
  {M : V → V → F} {S : K → V → Bool} {q : K → P} {cs : List K}
  {u a : V → P} {xs ys vs : List V} {es : List (V × V)}

def floorCost (S : K → V → Bool) (q : K → P) : List K → List V → P
  | [], _ => 0
  | k::ks, zs => copies (q k) (pop (S k) zs % 2) + floorCost S q ks zs

theorem split_price (row : ∀ i ∈ xs, a i = -u i) (col : ∀ j ∈ ys, a j = u j) :
    price a (xs++ys) = price (fun i => -u i) xs + price u ys := by
  rw [price_append]
  unfold price
  rw [List.map_congr_left row,List.map_congr_left col]

variable [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem lower (nn : ∀ k ∈ cs, 0 ≤ q k) (h : (ends es).Perm vs) :
    floorCost S q cs vs ≤ cost (sep S q cs) es ∧
      (floorCost S q cs vs = cost (sep S q cs) es →
        ∀ k ∈ cs, 0 < q k → crosses (S k) es ≤ 1) := by
  induction cs with
  | nil => rw [floorCost,cost_nil]; simp <;> grind
  | cons k ks ih =>
    obtain ⟨low,rest⟩ := ih (fun _ e => nn _ (List.mem_cons_of_mem _ e))
    obtain ⟨step,next⟩ := compare_one (a:=pop (S k) vs % 2) (b:=crosses (S k) es)
      (nn k List.mem_cons_self) (by rw [crossing_parity,pop_perm _ h]; omega)
      (fun _ => by omega)
    rw [floorCost,cost_cons]
    refine ⟨OrderedAdd.add_le_add step low,?_⟩
    intro eq i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact next (by grind)
    · exact rest (by grind) i hi

theorem saturated (nn : ∀ k ∈ cs, 0 ≤ q k)
    (bal : price a vs = floorCost S q cs vs)
    (h : (ends es).Perm vs)
    (feas : ∀ e ∈ es, sep S q cs e.1 e.2 ≤ a e.1 + a e.2) :
    (∀ e ∈ es, sep S q cs e.1 e.2 = a e.1 + a e.2) ∧
      ∀ k ∈ cs, 0 < q k → crosses (S k) es ≤ 1 := by
  obtain ⟨lo,cap⟩ := lower (S:=S) nn h
  have up := cost_dual feas
  have p := price_perm a h
  exact ⟨binding feas (by grind),cap (by grind)⟩

theorem term (nn : ∀ k ∈ cs, 0 ≤ q k) (feas : Feas M (sep S q cs) u)
    (dis : ∀ i ∈ xs, i ∉ ys)
    (bal : price (fun i => -u i) xs + price u ys = floorCost S q cs (xs++ys))
    (h : (ends es).Perm (xs++ys))
    (orient : ∀ e ∈ es, e.1 ∈ xs ∧ e.2 ∈ ys)
    (nz : ∀ e ∈ es, M e.1 e.2 ≠ 0) :
    (∀ e ∈ es, sep S q cs e.1 e.2 = -u e.1 + u e.2) ∧
      ∀ k ∈ cs, 0 < q k → crosses (S k) es ≤ 1 := by
  classical
  let p := fun i => if i ∈ xs then -u i else u i
  have r : ∀ i ∈ xs, p i = -u i := fun i hi => if_pos hi
  have c : ∀ j ∈ ys, p j = u j := fun j hj => if_neg (fun e => dis _ e hj)
  have ok : ∀ e ∈ es, sep S q cs e.1 e.2 ≤ p e.1 + p e.2 := by
    intro e he
    rw [r _ (orient e he).1,c _ (orient e he).2]
    exact feas _ _ (nz e he)
  obtain ⟨equal,cap⟩ := saturated nn ((split_price r c).trans bal) h ok
  refine ⟨?_,cap⟩
  intro e he
  rw [equal e he,r _ (orient e he).1,c _ (orient e he).2]

theorem tight (nn : ∀ k ∈ cs, 0 ≤ q k) (feas : Feas M (sep S q cs) u)
    (dis : ∀ i ∈ xs, i ∉ ys)
    (bal : price (fun i => -u i) xs + price u ys = floorCost S q cs (xs++ys))
    (h : (ends es).Perm (xs++ys))
    (orient : ∀ e ∈ es, e.1 ∈ xs ∧ e.2 ∈ ys)
    (nz : ∀ e ∈ es, M e.1 e.2 ≠ 0) :
    ∀ e ∈ es, sep S q cs e.1 e.2 = -u e.1 + u e.2 :=
  (term nn feas dis bal h orient nz).1

#print axioms split_price
#print axioms lower
#print axioms saturated
#print axioms term
#print axioms tight
end ParityShieldTerm
