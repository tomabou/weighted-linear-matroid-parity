import ParityShieldDet
import ParityShieldTerm

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
One balanced witness through the entire post-pivot repair program. For
the witness cut the tip is present. A strict descendant contributes both
endpoints. All other gates have both endpoints outside the positive cut.
-/
namespace ParityWitnessPass
open Lean.Grind ParityBud ParityRank ParityOptimal ParityConverse ParityPeelPass
  ParityFixDual ParityShieldPass ParityShieldTerm ParityShieldDet
variable {V F K P : Type} [Field F] [IntModule P]
  [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {M N : V → V → F} {xs ys : List V} {cs : List K}
  {S : K → V → Bool} {q : K → P} {u : V → P}
  {J : K} {ps : List (Gate V)}

theorem unchanged (nn : ∀ k ∈ cs, 0 ≤ q k)
    (a : Feas M (sep S q cs) u) (b : Feas N (sep S q cs) u)
    (dis : ∀ i ∈ xs, i ∉ ys)
    (bal : price (fun i => -u i) xs + price u ys = floorCost S q cs (xs++ys))
    (same : ∀ i ∈ xs, ∀ j ∈ ys, sep S q cs i j = -u i + u j → N i j = M i j) :
    minor N xs ys = minor M xs ys := by
  apply transfer
  intro es h e he
  rcases h with ⟨p,o,n⟩|⟨p,o,n⟩
  · exact same _ (o _ he).1 _ (o _ he).2 (tight nn b dis bal p o n e he)
  · exact same _ (o _ he).1 _ (o _ he).2 (tight nn a dis bal p o n e he)

def position (s : V → Bool) (xs ys : List V) (p : Gate V) : Prop :=
  (p.row ∈ xs ∨ ∀ i ∈ xs, p.mark i = false) ∧
    (p.col ∈ ys ∨ ∀ j ∈ ys, p.mark j = true) ∨
  (s p.row = false ∧ s p.col = false)

variable [DecidableEq V]
theorem preserved (nn : ∀ k ∈ cs, 0 ≤ q k)
    (sh : ∀ p ∈ ps, Shape S cs p)
    (eq : ∀ p ∈ ps, sep S q cs p.row p.col = -u p.row + u p.col)
    (ok : Feas M (sep S q cs) u) (l : legal M ps)
    (mem : J ∈ cs) (pos : 0 < q J)
    (inside : ∀ i ∈ xs++ys, S J i = true)
    (g : ∀ p ∈ ps, position (S J) xs ys p)
    (nd : (xs++ys).Nodup) (size : xs.length = ys.length)
    (bal : price (fun i => -u i) xs + price u ys = floorCost S q cs (xs++ys))
    (nz : minor M xs ys ≠ 0) :
    minor (run M ps) xs ys ≠ 0 := by
  obtain ⟨nx,ny,dis⟩ := List.nodup_append.mp nd
  induction ps generalizing M with
  | nil => exact nz
  | cons p ps ih =>
    have a := sh p List.mem_cons_self
    have b := eq p List.mem_cons_self
    have after := ParityFixDual.step nn a b ok l.1
    refine ih (fun t h => sh t (List.mem_cons_of_mem _ h))
      (fun t h => eq t (List.mem_cons_of_mem _ h)) after l.2
      (fun t h => g t (List.mem_cons_of_mem _ h)) ?_
    rcases g p List.mem_cons_self with ⟨r,c⟩|⟨r,c⟩
    · exact free_minor _ _ _ nx ny size (contains (minor_free _ _ _ nz) ny r c)
    · have hd : ∀ i ∈ xs, i ∉ ys := fun i hi hj => dis i hi i hj rfl
      rw [unchanged nn ok after hd bal]
      · exact nz
      intro i hi j hj tight₁
      have ti := inside i (List.mem_append.mpr (.inl hi))
      have tj := inside j (List.mem_append.mpr (.inr hj))
      exact new_fix nn a b ok l.1 mem (ti.trans tj.symm) (r.trans c.symm)
        (by simp [ti,r]) (by grind)

#print axioms unchanged
#print axioms preserved
end ParityWitnessPass
