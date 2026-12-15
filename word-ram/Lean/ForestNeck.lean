import ForestFork

/-!
The first receiver of the chosen compression. If the common block
itself is consumed, use its existing incoming edge (or no edge at a
source); with one shared outlet the first nonempty arm supplies it.
The construction only uses wired indices. Its inherited parent lies
outside all consumed units, even after many contractions.
-/
namespace ForestLine.Executable
open ParityGuard ParityUnits ParityGrowthFork ParitySenderTrack

variable {Q : Type} {g : Frame Nat Nat Q} {b : Units g Nat}
  {x y i j : Nat} {xs ys : List Nat} {c : Cutout}

def Cutout.neck (c : Cutout) :=
  if c.i = c.j then (c.xs ++ c.ys).headD 0 else c.i

def Cutout.parent (c : Cutout) (f : Nat → Nat) (prev : Nat → Option Nat) :=
  if c.i = c.j then some c.i else prev (f c.i)

def Cutout.height (c : Cutout) (f : Nat → Nat) (D : Nat → Nat) :=
  if c.i = c.j then D (f c.i) + 1 else D (f c.i)

namespace Fork
variable (h : Fork b x y c)
include h

theorem root : g.role c.neck = .plus ∧ g.block c.neck ∈ c.keys g.block ∧
    b.prev (g.block c.neck) = c.parent g.block b.prev := by
  unfold Cutout.neck Cutout.keys Cutout.parent
  dsimp only
  by_cases e : c.i = c.j
  · rw [ite_eq_left e,ite_eq_left e,ite_eq_left e]
    have pos := h.nonempty
    have l := h.left
    have r := h.right
    cases h₁ : c.xs with
    | nil =>
      cases h₂ : c.ys with
      | nil => simp [h₁,h₂] at pos
      | cons a as =>
        rw [h₂] at r
        cases r with
        | next s p _ =>
          exact ⟨s,by simp,e.symm ▸ p⟩
    | cons a as =>
      rw [h₁] at l
      cases l with
      | next s p _ =>
        exact ⟨s,by simp,p⟩
  rw [ite_eq_right e,ite_eq_right e,ite_eq_right e]
  exact ⟨ParitySenderTrack.start h.left,List.mem_cons_self,rfl⟩

theorem upper {k : Nat} (m : k ∈ c.keys g.block) :
    c.height g.block b.depth ≤ b.depth k := by
  unfold Cutout.keys at m
  dsimp only at m
  unfold Cutout.height
  split
  next e =>
    rw [ite_eq_left e] at m
    exact h.above _ m
  next e =>
    rw [ite_eq_right e] at m
    rcases List.mem_cons.mp m with rfl|m
    · exact Nat.le_refl _
    exact Nat.le_of_lt (h.above _ m)

theorem incoming {r : Nat} (e : c.parent g.block b.prev = some r) :
    g.role r = .plus ∧ b.depth (g.block r) < c.height g.block b.depth ∧
      g.block r ∉ c.keys g.block := by
  have top : g.role r = .plus ∧ b.depth (g.block r) < c.height g.block b.depth := by
    unfold Cutout.height
    unfold Cutout.parent at e
    split
    next eq =>
      rw [ite_eq_left eq] at e
      obtain rfl := Option.some.inj e
      exact ⟨ParitySenderTrack.start h.left,Nat.lt_succ_self _⟩
    next eq =>
      rw [ite_eq_right eq] at e
      exact b.parent _ _ (ParitySenderTrack.start h.left) e
  exact ⟨top.1,top.2,fun m => Nat.not_le.mpr top.2 (h.upper m)⟩

theorem chamber {k : Nat} (m : k ∈ c.keys g.block)
    (pr : b.prev k = none) : c.i ≠ c.j ∧ g.block c.i = k ∧ c.parent g.block b.prev = none := by
  have notArm : k ∉ (c.xs ++ c.ys.reverse).map g.block := by
    rw [List.map_append,List.map_reverse,List.mem_append,List.mem_reverse]
    rintro (l|r)
    · obtain ⟨_,eq,_⟩ := prior h.left l
      rw [pr] at eq; contradiction
    obtain ⟨_,eq,_⟩ := prior h.right r
    rw [pr] at eq; contradiction
  unfold Cutout.keys at m
  dsimp only at m
  split at m
  · contradiction
  next e =>
    obtain rfl := (List.mem_cons.mp m).resolve_right notArm
    exact ⟨e,rfl,by rw [Cutout.parent,ite_eq_right e,pr]⟩

#print axioms root
#print axioms upper
#print axioms incoming
#print axioms chamber

end Fork
end ForestLine.Executable
