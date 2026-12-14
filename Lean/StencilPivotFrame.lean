import StencilPivotScalar
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A pivot modifies neither the buffered store nor any field word in
the caller's pre-chart area. The scalar reciprocal and both streams
are staged beyond the current allocation frontier. -/
namespace StencilPivotFrame
open Lean.Grind StencilPort StencilRelink StencilShearScalar StencilQuiet ParityMachine
open RollCode (Tape)
open TensorBlocks (Table)
open FiveStore (Store)

variable {F : Type} {x y z : Tape F} {N w D B E : Nat} {t : Table}

structure Kept (x y : Tape F) (B E : Nat) : Prop where
  fixed : ∀ k, Fixed k → y.ix k=x.ix k
  old : ∀ k, 3≤k → (k<B ∨ E≤k) → y.mem k=x.mem k

theorem Kept.refl (x : Tape F) (B E : Nat) : Kept x x B E :=
  ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩

theorem Kept.trans {A : Nat} (p : Kept x y A B) (q : Kept y z B E) (h : A≤B) (l : B≤E) :
    Kept x z A E :=
  ⟨fun _ a => (q.fixed _ a).trans (p.fixed _ a),
    fun _ a _ => (q.old _ a (by omega)).trans (p.old _ a (by omega))⟩

theorem Kept.front (p : Kept x y B E) : y.ix 2=x.ix 2 := p.fixed _ (by unfold Fixed;decide)

theorem Kept.inv (p : Kept x y B E) (h : x.ix 2<B) (lo : 3≤x.ix 2) :
    y.mem (y.ix 2)=x.mem (x.ix 2) := by rw [p.front,p.old _ lo (.inl h)]

variable [Field F] {s : Store F}

theorem lowFront (b : Buffer t s N w D x) : 3≤x.ix 2 :=
  Nat.le_trans (StencilBufferIO.floor t) b.live.factors.reserve

omit [Field F] in
theorem Kept.pair (p : Kept x y B E) (h : x.ix 2≤B) :
    ∃ z, Preserve x z ∧ Hold z y := by
  let z := {x with mem := put x.mem 2 (y.mem 2)}
  refine ⟨z,⟨fun _ _ => rfl,?_⟩,p.fixed,?_⟩
  · intro k l _
    simp [z,put,show k≠2 by omega]
  intro k lo hi
  change k<x.ix 2 at hi
  by_cases e : k=2
  · subst k;simp [z,put]
  simp [z,put,e,p.old _ (by omega : 3≤k) (.inl (by omega))]

theorem Kept.live (p : Kept x y B E) (b : Buffer t s N w D x) (h : x.ix 2≤B) :
    Buffer t s N w D y := by
  obtain ⟨z,f,g⟩ := p.pair h
  have u := f.live b
  have hi := low t
  exact ⟨g.live u.live,g.indexed u.live u.directory,
    by rw [g.fixed _ (by unfold Fixed;omega)];exact u.ptr,u.small⟩

theorem Kept.frame (p : Kept x y B E) (b : Buffer t s N w D x) (h : x.ix 2≤B) :
    StencilRelink.Frame t N D x y := by
  obtain ⟨z,f,g⟩ := p.pair h
  have u := f.live b
  exact (f.frame b).trans (StencilRelink.old (StencilDetach.unchanged u.live g) u.ptr)

#print axioms Kept.inv
#print axioms Kept.live
#print axioms Kept.frame
end StencilPivotFrame
