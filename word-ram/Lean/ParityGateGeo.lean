import ParitySplitDual
import ParityPeelPass

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Separation along a step-1 copy. Each cut that separates the pair
must induce the same partition as its two masks. Every other cut
is constant on at least one of the two sides.
-/
namespace ParityGateGeo
open Lean.Grind ParityBud ParityPeelPass
variable {V K P : Type} {S : K → V → Bool} {cs : List K} {p : Gate V}
    {x y i j : V}

def Geometry (S : K → V → Bool) (cs : List K) (p : Gate V) :=
  ∀ k ∈ cs, (∀ i, p.mark i = true → S k i = S k p.row) ∨
    (∀ i, p.mark i = false → S k i = S k p.col)

variable [IntModule P]

theorem split (q : K → P) (geom : Geometry S cs p)
    (shape : ∀ k ∈ cs, S k p.row ≠ S k p.col → ∀ i, (S k i = S k p.row ↔ p.mark i = true))
    (hx : p.mark x = true) (hy : p.mark y = false) :
    sep S q cs x y = sep S q cs x p.row + sep S q cs p.row p.col + sep S q cs p.col y := by
  induction cs with
  | nil => simp [sep]; grind
  | cons k ks ih =>
    have e := ih (fun l hl => geom l (List.mem_cons_of_mem _ hl))
      (fun l hl => shape l (List.mem_cons_of_mem _ hl))
    simp only [sep]
    by_cases eq : S k p.row = S k p.col
    · rcases geom k List.mem_cons_self with g|g
      · rw [g x hx,eq]; grind
      · rw [g y hy,eq]; grind
    · have l := (shape k List.mem_cons_self eq x).mpr hx
      have r := shape k List.mem_cons_self eq y
      have c : S k y = S k p.col := by cases a : S k p.row <;> cases b : S k p.col <;> grind
      rw [l,c]; grind

theorem left (q : K → P) (geom : Geometry S cs p)
    (shape : ∀ k ∈ cs, S k p.row ≠ S k p.col → ∀ i, (S k i = S k p.row ↔ p.mark i = true))
    (hx : p.mark x = true) (hy : p.mark y = false) (hi : p.mark i = true) :
    sep S q cs i p.row + sep S q cs x y = sep S q cs i y + sep S q cs x p.row := by
  rw [split q geom shape hx hy,split q geom shape hi hy]; grind

theorem right (q : K → P) (geom : Geometry S cs p)
    (shape : ∀ k ∈ cs, S k p.row ≠ S k p.col → ∀ i, (S k i = S k p.row ↔ p.mark i = true))
    (hx : p.mark x = true) (hy : p.mark y = false) (hj : p.mark j = false) :
    sep S q cs p.col j + sep S q cs x y = sep S q cs x j + sep S q cs p.col y := by
  rw [split q geom shape hx hy,split q geom shape hx hj]; grind

#print axioms split
#print axioms left
#print axioms right
end ParityGateGeo
