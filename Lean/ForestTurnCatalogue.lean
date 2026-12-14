import ForestTurn
namespace ForestLine.Executable.Book.Turning
open Lean.Grind ParityCode ParityPrice ParityGuard ParityUnits
variable {P : Type} [IntModule P] [LE P] {s : Book P} {sc : Scalars P} {i j k d r : Nat}
  (a : s.Turning sc d r)
include a

theorem center : (s.reorient d).Card sc (s.g.block d) := by
  obtain ⟨n,w⟩ := a.reverse
  refine Or.inl ⟨n,?_,?_,?_,fun _ => w.normal⟩
  · intro i
    constructor
    · intro m
      have key : s.Exposed (s.g.block d) i := (w.ports i).mpr (.inl m)
      have neq : i ≠ d := by rintro rfl; exact w.stem m
      exact ⟨by simp only [reorient,ite_eq_left key.2,ite_eq_left (And.intro key.1 neq)],key.2⟩
    rintro ⟨m,e⟩
    change s.g.block i = s.g.block d at e
    have p : s.candidate i = true ∧ i ≠ d := by
      apply Classical.byContradiction; intro h
      simp only [reorient,ite_eq_left e,ite_eq_right h] at m
      contradiction
    exact ((w.ports i).mp ⟨p.1,e⟩).resolve_right p.2
  · intro i
    change s.Exposed (s.g.block d) i ↔ n.live i ∨ _
    rw [w.ports,a.earlier]
    simp [reorient]
  · change n.Price sc s.g.h ((s.reorient d).input ((s.reorient d).prev (s.g.block d)))
    have e : s.g.h r = - s.g.h d := by have T := a.tight; grind
    rw [a.base,a.parent,input,e]
    exact w.price

theorem outerCard (mi : (s.reorient d).g.role i = .plus) (out : s.g.block i ≠ s.g.block d) :
    (s.reorient d).Card sc (s.g.block i) := by
  rw [outside out] at mi
  have same : (s.reorient d).gate (s.g.block i) = s.gate (s.g.block i) := by
    simp only [reorient,ite_eq_right out]
  have pr : (s.reorient d).prev (s.g.block i) ≠ none ↔ s.prev (s.g.block i) ≠ none := by
    simp [reorient]
  rcases a.book.card _ mi with ⟨n,v⟩ | ⟨z,n,v⟩
  · refine Or.inl ⟨n,fun j => (v.names j).trans (extAt out j).symm,?_,?_,fun p => v.normal (pr.mp p)⟩
    · intro j
      rw [same,pr]
      exact v.ports j
    rw [a.base]
    exact v.price
  refine Or.inr ⟨z,n,pr.mpr v.parent,fun j => (extAt out j).trans (v.names j),
    v.ports,v.stem,?_,v.price,v.normal⟩
  rw [same]
  exact v.entry

theorem catalogue : (s.reorient d).Catalogue sc := by
  constructor
  · intro i mi
    change (s.reorient d).Card sc (s.g.block i)
    by_cases e : s.g.block i = s.g.block d
    · rw [e]; exact a.center
    exact a.outerCard mi e
  intro i z mi p
  change (s.reorient d).prev (s.g.block i) = some z at p
  change (s.reorient d).g.role z = .plus ∧
    s.depth (s.g.block z) < s.depth (s.g.block i) ∧
    (s.reorient d).g.role ((s.reorient d).gate (s.g.block i)) ≠ .plus ∧
    s.g.h z + s.g.h ((s.reorient d).gate (s.g.block i)) = 0
  by_cases e : s.g.block i = s.g.block d
  · rw [e,a.earlier] at p
    cases p
    have same : (s.reorient d).gate (s.g.block d) = d := by simp [reorient]
    rw [e,same,outside a.outer]
    have old := a.book.parent _ _ a.sends a.parent
    exact ⟨old.1,old.2.1,by simp [reorient],a.tight⟩
  rw [outside e] at mi
  change (s.prev _).map _ = some _ at p
  cases pi' : s.prev (s.g.block i) with
  | none => simp [pi'] at p
  | some y =>
    rw [pi',Option.map_some] at p
    cases p
    obtain ⟨sy,lt,off,eq⟩ := a.book.parent _ _ mi pi'
    have m := (a.book.entrance mi pi').2
    have ex : s.g.block (s.gate (s.g.block i)) ≠ s.g.block d := fun w => e (m.symm.trans w)
    have same : (s.reorient d).gate (s.g.block i) = s.gate (s.g.block i) := by
      simp only [reorient,ite_eq_right e]
    rw [same,a.group,a.price,outside ex]
    exact ⟨a.carries sy,lt,off,eq⟩

#print axioms center
#print axioms outerCard
#print axioms catalogue
end ForestLine.Executable.Book.Turning
