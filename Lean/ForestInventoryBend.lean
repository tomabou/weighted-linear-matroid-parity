import ForestInventoryArc

/-!
Orient both arms even if one of them is empty. At a shared exit the
first gate must be the precise one used by the clipping operation.
At distinct exits the common block, not the next block, supplies it.
-/
namespace ForestLine.Executable.Book
open Lean.Grind ParityCode ParityPrice ParityGuard ParityUnits
  ParitySenderTrack ForestChain ParityGrowthFork
variable {P : Type} [IntModule P] [LE P] {s : Book P} {i j x y : Nat}
  {sc : Scalars P} {b : Units s.g Nat} {c : Cutout}

def tailKeys (s : Book P) (c : Cutout) := (c.xs ++ c.ys.reverse).map s.g.block
def mouth (s : Book P) (c : Cutout) := s.gate (s.g.block c.neck)
def tipKey (s : Book P) (c : Cutout) := c.leader s.g.block
def before (s : Book P) (c : Cutout) := c.parent s.g.block s.prev
def activeKey (s : Book P) (c : Cutout) (k : Nat) := k ∈ c.keys s.g.block
instance (s : Book P) (c : Cutout) (k : Nat) : Decidable (s.activeKey c k) :=
  inferInstanceAs (Decidable (k ∈ c.keys s.g.block))

def keep (s : Book P) (c : Cutout) (i : Nat) :=
  s.candidate i = true ∧ s.activeKey c (s.g.block i) ∧
    (s.before c = none ∨ i ≠ s.mouth c)
instance (s : Book P) (c : Cutout) (i : Nat) : Decidable (s.keep c i) := by
  unfold keep; infer_instance

structure Arc (s : Book P) (sc : Scalars P) (c : Cutout)
    (A : Nat → Prop) (a : Segment Nat s.ls s.sign A) : Prop where
  price : a.Price sc s.g.h
  entry : s.g.h c.i + s.g.h a.b.last = 0
  exit : s.g.h c.j + s.g.h a.f.last = 0
  first : c.i = c.j → a.b.last = s.mouth c
  area : ∀ k, A k ↔ s.owner k ∈ s.tailKeys c
  point : ∀ k, a.point k ↔ s.candidate k = true ∧ s.g.block k ∈ s.tailKeys c

omit [IntModule P] [LE P] in
theorem tail (s : Book P) (c : Cutout) (k : Nat) :
    k ∈ s.tailKeys c ↔ k ∈ c.xs.map s.g.block ∨ k ∈ c.ys.map s.g.block := by
  rw [tailKeys,List.map_append,List.map_reverse,List.mem_append,List.mem_reverse]

#print axioms tail

namespace Catalogue
variable (h : s.Catalogue sc) (prev : b.prev = s.prev)
include h prev

theorem orient (f : Fork b x y c) (eq : s.g.h x + s.g.h y = 0) :
    ∃ A, ∃ a : Segment Nat s.ls s.sign A, s.Arc sc c A a := by
  have nd := f.unique
  rw [List.map_append,List.map_reverse,List.nodup_append] at nd
  have sep (k : Nat) (l : k ∈ c.xs.map s.g.block) (r : k ∈ c.ys.map s.g.block) :=
    nd.2.2 _ l _ (List.mem_reverse.mpr r) rfl
  by_cases empty : c.xs = []
  · have ne : c.ys ≠ [] := by
      intro z
      have p := f.nonempty
      simp [empty,z] at p
    obtain ⟨A,a,q⟩ := h.bend prev f.right f.left ne (fun k l r => sep k r l)
      (by rw [AddCommMonoid.add_comm,eq])
    have area (k : Nat) := (q.area k).trans (or_comm.trans (s.tail c _).symm)
    have point (k : Nat) : a.point k ↔ s.candidate k = true ∧ s.g.block k ∈ s.tailKeys c := by
      rw [q.point,tail]
      unfold member
      grind
    by_cases same : c.i = c.j
    · refine ⟨A,a,q.price,?_,?_,?_,area,point⟩
      · rw [same]; exact q.entry
      · rw [←same]; exact q.exit
      intro _
      simpa only [mouth,Cutout.neck,ite_eq_left same,empty,List.nil_append] using q.first
    refine ⟨A,a.reverse,a.reversePrice q.price,q.exit,q.entry,
      fun e => False.elim (same e),area,?_⟩
    exact fun k => or_comm.trans (point k)
  obtain ⟨A,a,q⟩ := h.bend prev f.left f.right empty sep eq
  refine ⟨A,a,q.price,q.entry,q.exit,?_,fun k => (q.area k).trans (s.tail c _).symm,?_⟩
  · intro same
    rw [q.first,mouth,Cutout.neck,ite_eq_left same]
    cases e : c.xs with
    | nil => contradiction
    | cons => rfl
  intro k
  rw [q.point,tail]
  unfold member
  grind

#print axioms orient

end Catalogue
end ForestLine.Executable.Book
