import ForestDeskClip
import ParityClipGraft

/-!
# Exact row indicators through a raw fold

The stored side bit of a live point is correct at every new
physical coordinate. This property ties the position test in the
dual clip scheduler to the actual orientation of a parent entry.
-/
namespace ForestLine.Executable.Desk
open Lean.Grind ParityPrice ParityCode ParityGuard ParityUnits
variable {F P : Type} {a : Desk F P} {c : Cutout} {x y i r z t d : Nat}

def Oriented (a : Desk F P) :=
  (∀ i ∈ a.shelf.rows, a.s.g.pos i = true) ∧
  (∀ i ∈ a.shelf.cols, a.s.g.pos i = false)

variable [Field F]

theorem Oriented.front (o : a.Oriented) (sp : a.shelf.Sparse) :
    ParityClipGraft.Front a.s.g a.shelf.axes a.shelf.M := by
  intro i j nz
  obtain ⟨x,y⟩ := sp.2 _ _ nz
  exact ⟨o.1 i x,o.2 j y,fun _ => ⟨List.mem_append_left _ x,List.mem_append_right _ y⟩⟩

variable [IntModule P] [LE P] {sc : Scalars P}
  {u : Units a.s.g Nat}

omit [Field F] in
theorem sideKept (fresh : a.shelf.Fresh (a.tag c t d)) (old : i ∈ a.shelf.axes) :
    (a.s.fold c t d).g.pos i = a.s.g.pos i := by
  have free : i ≠ t ∧ i ≠ d := Shelf.freed fresh old
  simp only [Book.fold,ite_eq_right free.1,ite_eq_right free.2]

omit [Field F] in
theorem newSides (fresh : a.shelf.Fresh (a.tag c t d)) (stem : a.s.before c = some z) :
    (a.s.fold c t d).g.pos t = a.s.g.pos z ∧
    (a.s.fold c t d).g.pos d = !a.s.g.pos z := by
  have dt : d ≠ t := Ne.symm fresh.2.2
  simp only [Book.fold,stem,Option.getD_some,ite_eq_right dt,↓reduceIte,and_self]

theorem LiveState.oriented (v : a.LiveState sc) (o : a.Oriented)
    (prev : u.prev = a.s.prev) (f : Fork u x y c) (fresh : a.shelf.Fresh (a.tag c t d)) :
    (a.clip c t d).Oriented := by
  let b := a.s.fold c t d
  have rows : ∀ i ∈ a.shelf.rows, b.g.pos i = true :=
    fun i hi => (sideKept fresh (List.mem_append_left _ hi)).trans (o.1 i hi)
  have cols : ∀ i ∈ a.shelf.cols, b.g.pos i = false :=
    fun i hi => (sideKept fresh (List.mem_append_right _ hi)).trans (o.2 i hi)
  have row (r : Nat) (v : b.g.pos r = true) : ∀ i ∈ a.shelf.B ++ r::a.shelf.D,
      b.g.pos i = true := by
    intro i m
    rcases List.mem_append.mp m with z|z
    · exact rows _ (List.mem_append_left _ z)
    rcases List.mem_cons.mp z with rfl|z
    · exact v
    exact rows _ (List.mem_append_right _ z)
  have col (r : Nat) (v : b.g.pos r = false) : ∀ i ∈ a.shelf.N ++ r::a.shelf.E,
      b.g.pos i = false := by
    intro i m
    rcases List.mem_append.mp m with z|z
    · exact cols _ (List.mem_append_left _ z)
    rcases List.mem_cons.mp z with rfl|z
    · exact v
    exact cols _ (List.mem_append_right _ z)
  change (∀ i ∈ (a.shelf.applyClip (a.tag c t d)).rows, b.g.pos i = true) ∧
    (∀ i ∈ (a.shelf.applyClip (a.tag c t d)).cols, b.g.pos i = false)
  rw [Shelf.applyClip]
  cases st : (a.tag c t d).stem with
  | none => exact ⟨rows,cols⟩
  | some r =>
    obtain ⟨p,q⟩ := newSides fresh (z:=r) st
    dsimp only
    split
    next hr =>
      rw [o.1 _ hr] at p q
      exact ⟨row t p,col d q⟩
    next hr =>
      have edge := (v.oldStem prev f (z:=r) st).2.2
      have hc := (List.mem_append.mp (Shelf.places v.sparse edge).1).resolve_left hr
      rw [o.2 _ hc] at p q
      exact ⟨row d q,col t p⟩

#print axioms Oriented.front
#print axioms sideKept
#print axioms newSides
#print axioms LiveState.oriented
end ForestLine.Executable.Desk
