import ParityPeelMixed
import ParityBud

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! 正規化された往復の掃き出しに対する双対制約 DF2 の保存。 -/
namespace ParityFixDual
open Lean.Grind ParityPeelPass ParityBud
variable {V K F P : Type} [Field F] [IntModule P] [LE P]

def Feas (M : V → V → F) (Q : V → V → P) (u : V → P) :=
  ∀ i j, M i j ≠ 0 → Q i j ≤ -u i + u j

def Shape (S : K → V → Bool) (cs : List K) (p : Gate V) :=
  ∀ k ∈ cs, S k p.row ≠ S k p.col → ∀ i, (S k i = S k p.row ↔ p.mark i = true)

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {S : K → V → Bool} {cs : List K} {q : K → P} {p : Gate V} {ps : List (Gate V)}
  {i j : V} {M : V → V → F} {u : V → P}

theorem cut (s : V → Bool) (w : P) (nn : 0 ≤ w)
    (hs : s p.row ≠ s p.col → ∀ i, (s i = s p.row ↔ p.mark i = true))
    (hit : p.mark i = true ∨ p.mark j = false) :
    (if s i = s j then 0 else w) + (if s p.row = s p.col then 0 else w) ≤
      (if s i = s p.col then 0 else w) + (if s p.row = s j then 0 else w) := by
  by_cases e : s p.row = s p.col
  · rw [e]
    split <;> split <;> split <;> split <;> grind
  rcases hit with a|b
  · rw [(hs e i).mpr a]
    grind
  · have z : s j ≠ s p.row := fun r => by have := (hs e j).mp r; grind
    have eq : s j = s p.col := by cases t : s p.row <;> grind
    rw [eq]
    grind

theorem rectangle (nn : ∀ k ∈ cs, 0 ≤ q k) (hs : Shape S cs p)
    (hit : p.mark i = true ∨ p.mark j = false) :
    sep S q cs i j + sep S q cs p.row p.col ≤
      sep S q cs i p.col + sep S q cs p.row j := by
  induction cs with
  | nil => rw [sep,sep,sep,sep]; grind
  | cons k ks ih =>
    have a := cut (S k) (q k) (nn k List.mem_cons_self) (hs k List.mem_cons_self) hit
    have b := ih (fun c hc => nn c (List.mem_cons_of_mem _ hc))
      (fun c hc => hs c (List.mem_cons_of_mem _ hc))
    simp only [sep]
    grind

variable [DecidableEq V]

theorem step (nn : ∀ k ∈ cs, 0 ≤ q k) (hs : Shape S cs p)
    (equal : sep S q cs p.row p.col = -u p.row + u p.col)
    (feas : Feas M (sep S q cs) u) (l : Pivot M p) :
    Feas (fix M p) (sep S q cs) u := by
  intro i j ne
  by_cases old : M i j ≠ 0
  · exact feas i j old
  have diff : fix M p i j ≠ M i j := fun e => old (e ▸ ne)
  have a := feas i p.col (fun h => diff (same l i j (.inl h)))
  have b := feas p.row j (fun h => diff (same l i j (.inr h)))
  have hit : useR p i ∨ useC p j := by
    apply Classical.byContradiction
    intro no
    exact diff ((value_fix l i j).trans (if_neg no))
  have c := rectangle nn hs (Or.imp And.left And.left hit)
  grind

theorem preserve (nn : ∀ k ∈ cs, 0 ≤ q k) (hs : ∀ p ∈ ps, Shape S cs p)
    (equal : ∀ p ∈ ps, sep S q cs p.row p.col = -u p.row + u p.col)
    (feas : Feas M (sep S q cs) u) (l : legal M ps) :
    Feas (run M ps) (sep S q cs) u := by
  induction ps generalizing M with
  | nil => exact feas
  | cons p ps ih =>
    exact ih (fun t h => hs t (List.mem_cons_of_mem _ h))
      (fun t h => equal t (List.mem_cons_of_mem _ h))
      (step nn (hs p List.mem_cons_self) (equal p List.mem_cons_self) feas l.1) l.2

#print axioms cut
#print axioms rectangle
#print axioms step
#print axioms preserve
end ParityFixDual
