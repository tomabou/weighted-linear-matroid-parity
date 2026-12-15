import ForestCatalogue

/-!
Lift the two *computed* old walks to price-bearing segments, without
any hypothesis on segment injectivity or a bound on the number of
outlets of an internal unit. Each segment sees precisely the entire
candidate roster of the blocks it traverses.
-/
namespace ForestLine.Executable.Book
open Lean.Grind ParityCode ParityPrice ParityPriceRead ParityGuard ParityUnits
  ParitySenderTrack ForestChain ParityGrowthFork
variable {P : Type} [IntModule P] [LE P] {s : Book P} {i j x y : Nat}
  {sc : Scalars P} {b : Units s.g Nat} {xs ys : List Nat}

def member (s : Book P) (xs : List Nat) (v : Nat) :=
  s.candidate v = true ∧ s.g.block v ∈ xs.map s.g.block

structure Side (s : Book P) (sc : Scalars P) (i x : Nat) (xs : List Nat)
    (A : Nat → Prop) (a : Segment Nat s.ls s.sign A) : Prop where
  price : a.Price sc s.g.h
  entry : s.g.h i + s.g.h a.b.last = 0
  last : a.f.last = x
  first : a.b.last = s.gate (s.g.block (xs.headD 0))
  area : ∀ k, A k ↔ s.owner k ∈ xs.map s.g.block
  point : ∀ k, a.point k ↔ s.member xs k

namespace Catalogue
variable (h : s.Catalogue sc) (prev : b.prev = s.prev)
include h prev

theorem side (w : Way b i xs x) (ne : xs ≠ []) :
    ∃ A, ∃ a : Segment Nat s.ls s.sign A, s.Side sc i x xs A a := by
  induction w with
  | last => contradiction
  | @next i j js x sj link rest ih =>
    rw [prev] at link
    obtain ⟨a,p,leave,enter,points⟩ := h.traversal sj link
    have eq : s.g.h i + s.g.h a.b.last = 0 := by
      rw [enter]
      exact (h.parent j i sj link).2.2.2
    by_cases stop : js = []
    · subst js
      cases rest
      refine ⟨_,a,p,eq,leave,enter,?_,?_⟩
      · intro k; simp [Own]
      intro k
      rw [points]
      simp [Exposed,member]
    obtain ⟨B,q,c⟩ := ih stop
    have apart : Apart (s.Own (s.g.block j)) B := by
      intro k m e
      have z := higherThan rest ((c.area k).mp e)
      change s.owner k = s.g.block j at m
      exact Nat.lt_irrefl _ (m ▸ z)
    have dis : Apart a.point q.point := by
      intro k m e
      have z := higherThan rest ((c.point k).mp e).2
      exact Nat.lt_irrefl _ (((points _).mp m).2 ▸ z)
    refine ⟨_,a.join q apart dis,
      a.carry q apart dis p c.price (by rw [leave]; exact c.entry),
      eq,c.last,enter,?_,?_⟩
    · intro k
      change s.owner k = s.g.block j ∨ B k ↔ _
      rw [c.area,List.map_cons,List.mem_cons]
    intro k
    change (a.f.live k ∨ q.f.live k) ∨ (q.b.live k ∨ a.b.live k) ↔ _
    have left := points k
    have right := c.point k
    unfold Segment.point at left right
    unfold Exposed at left
    unfold member at right ⊢
    rw [List.map_cons,List.mem_cons]
    grind

structure Bend (s : Book P) (sc : Scalars P) (i j : Nat) (xs ys : List Nat)
    (A : Nat → Prop) (a : Segment Nat s.ls s.sign A) : Prop where
  price : a.Price sc s.g.h
  entry : s.g.h i + s.g.h a.b.last = 0
  exit : s.g.h j + s.g.h a.f.last = 0
  first : a.b.last = s.gate (s.g.block (xs.headD 0))
  area : ∀ k, A k ↔ s.owner k ∈ xs.map s.g.block ∨ s.owner k ∈ ys.map s.g.block
  point : ∀ k, a.point k ↔ s.member xs k ∨ s.member ys k

theorem bend (l : Way b i xs x) (r : Way b j ys y) (ne : xs ≠ [])
    (distinct : ∀ k ∈ xs.map s.g.block, k ∉ ys.map s.g.block) (eq : s.g.h x + s.g.h y = 0) :
    ∃ A, ∃ a : Segment Nat s.ls s.sign A, Bend s sc i j xs ys A a := by
  obtain ⟨A,a,p⟩ := h.side prev l ne
  by_cases stop : ys = []
  · subst ys
    cases r
    refine ⟨A,a,p.price,p.entry,?_,p.first,?_,?_⟩
    · rw [p.last,AddCommMonoid.add_comm,eq]
    · intro k; simp [p.area]
    intro k; simp [p.point,member]
  obtain ⟨B,q,c⟩ := h.side prev r stop
  have apart : Apart A B := fun i m e => distinct _ ((p.area i).mp m) ((c.area i).mp e)
  have dis : Apart a.point q.point := fun i m e =>
    distinct _ ((p.point i).mp m).2 ((c.point i).mp e).2
  refine ⟨_,a.bridge q apart dis,a.bridgePrice q dis apart p.price c.price
    (by rw [p.last,c.last,eq]),p.entry,c.entry,p.first,?_,?_⟩
  · intro k; exact or_congr (p.area k) (c.area k)
  intro k
  exact (a.bridgePoint q dis apart k).trans (or_congr (p.point k) (c.point k))

#print axioms side
#print axioms bend

end Catalogue
end ForestLine.Executable.Book
