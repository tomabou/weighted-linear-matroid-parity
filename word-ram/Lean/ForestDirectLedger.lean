import ForestCutShear
/-!
# Both direct updates admit the standard physical replay

All role labels here belong to the post-update Book. In particular
the outgoing bud of a reverse collision is negative in that frame.
The old matrix is used for every contact premise.
-/
namespace ForestLine.Executable.Desk
open Lean.Grind ParityPrice ParityCode ParityGuard ParityProjection ParityUnits
  ParityClipGraft ParityTermination ParityProgressWitness
variable {F P : Type} [Field F] [IntModule P] [LE P]
  {a : Desk F P} {i j d y r : Nat} {sc : Scalars P} {buds : List Nat}
  (v : a.LiveState sc) (o : a.Oriented)
include v o

theorem scrubLocal (p : a.Direct y r) (m : a.s.entry y ∈ buds) :
    LocalGraft (a.scrub y r).s.g buds a.shelf.axes a.shelf.M (a.clearOp y r) := by
  have edge : Touch a.shelf.M r (a.s.entry y) := v.links _ _ p.plus p.parent
  have fr := o.front v.sparse
  obtain ⟨opp,nz⟩ := outgoing (i:=y) (s:=a.s) fr edge
  have side := (aimed (s:=a.s) fr opp p.hit).1
  obtain ⟨sender,_,off,eq⟩ := v.book.parent _ _ p.plus p.parent
  obtain ⟨candidate,same⟩ := v.book.entrance p.plus p.parent
  have quiet := v.notIdle candidate
  have down : a.s.g.role (a.s.entry y) = .minus := by
    unfold Book.entry
    cases e : a.s.g.role (a.s.gate (a.s.g.block y)) <;> grind only
  exact ⟨m,v.live p.plus,v.live sender,rfl,side,opp,same,
    fun e => scrubOuter v p (e.trans same),sender,p.plus,down,eq,p.tie,nz⟩

theorem swingLocal (t : a.s.Turning sc d r) (hit : Touch a.shelf.M r d) (m : d ∈ buds) :
    LocalGraft (a.swing d r).s.g buds a.shelf.axes a.shelf.M (a.operation d r) := by
  have edge : Touch a.shelf.M r (a.s.entry d) := v.links _ _ t.sends t.parent
  have fr := o.front v.sparse
  obtain ⟨opp,nz⟩ := outgoing (i:=a.s.entry d) (s:=a.s) fr hit
  have side := (aimed (s:=a.s) fr opp edge).1
  obtain ⟨sender,_,_,eq⟩ := v.book.parent _ _ t.sends t.parent
  have down : (a.s.reorient d).g.role d = .minus := by simp [Book.reorient]
  exact ⟨m,v.bound _ t.marked.1,v.live sender,rfl,side,opp,t.marked.2.symm,t.outer,
    (Book.Turning.outside t.outer).trans sender,t.newPort,down,t.tight,eq,nz⟩

theorem scrubReplay (p : a.Direct y r) (m : a.s.entry y ∈ buds) :
    Replay (a.scrub y r).s.g buds a.shelf.axes a.shelf.M [a.clearOp y r] ∧
    runAll a.shelf.M [a.clearOp y r] = (a.scrub y r).shelf.M :=
  ⟨.cons (scrubLocal v o p m) (.empty _),rfl⟩

theorem swingReplay (t : a.s.Turning sc d r) (hit : Touch a.shelf.M r d) (m : d ∈ buds) :
    Replay (a.swing d r).s.g buds a.shelf.axes a.shelf.M [a.operation d r] ∧
    runAll a.shelf.M [a.operation d r] = (a.swing d r).shelf.M :=
  ⟨.cons (swingLocal v o t hit m) (.empty _),rfl⟩

omit v o

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {S : Nat → Nat → Bool} {q p : Nat → Lex P} {cs : List Nat}

structure Ledger (a : Desk F P) (S : Nat → Nat → Bool) (q : Nat → Lex P)
    (cs : List Nat) (p : Nat → Lex P) (buds : List Nat) : Prop where
  nonneg : ∀ k ∈ cs, 0 ≤ q k
  bare : ∀ z ∈ buds, ∀ k ∈ cs, S k z = false
  prices : ∀ x, a.s.candidate x = true → a.s.g.h x = height S cs p q x
  dual : CutShear.Feasible S q cs p a.shelf.M

namespace Ledger
variable (l : a.Ledger S q cs p buds)
include l

omit [LT P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem pricesAt (z w : Nat) (mz : z ∈ buds)
    (cz : a.s.candidate z = true) (cw : a.s.candidate w = true)
    (same : a.s.g.h z = a.s.g.h w) :
    CutShear.Prices S q cs p z w := by
  refine ⟨l.nonneg,?_,?_⟩
  · intro k m on
    rw [l.bare z mz k m] at on
    contradiction
  rw [←l.prices _ cz,←l.prices _ cw,same]
  exact Std.le_refl _

omit [LT P] [Std.LawfulOrderLT P]

theorem cleared (v : a.LiveState sc) (s : a.Direct y r) (m : a.s.entry y ∈ buds) :
    (a.scrub y r).Ledger S q cs p buds ∧
    ∀ k ∈ cs, 0 < q k → S k y = true →
      ∀ i j, S k i = S k j → ParityBud.sep S q cs i j = p i + p j →
      (a.scrub y r).shelf.M i j = a.shelf.M i j := by
  have atH := l.pricesAt _ _ m (v.book.entrance s.plus s.parent).1
    (v.book.candidate s.plus) (scrubPrice v s).symm
  refine ⟨⟨l.nonneg,l.bare,l.prices,CutShear.Prices.preserved (e:=a.clearOp y r) atH l.dual⟩,?_⟩
  intro k mk pos on i j same eq
  have diff : S k (a.s.entry y) ≠ S k y := by rw [l.bare _ m _ mk,on]; decide
  exact CutShear.Prices.tightSame (e:=a.clearOp y r) atH l.dual mk pos diff same eq

theorem turned (t : a.s.Turning sc d r) (m : d ∈ buds) :
    (a.swing d r).Ledger S q cs p buds ∧
    ∀ k ∈ cs, 0 < q k → S k (a.s.entry d) = true →
      ∀ i j, S k i = S k j → ParityBud.sep S q cs i j = p i + p j →
      (a.swing d r).shelf.M i j = a.shelf.M i j := by
  have atH := l.pricesAt _ _ m (t.book.candidate t.sends) t.marked.1 t.equal.symm
  refine ⟨⟨l.nonneg,l.bare,l.prices,CutShear.Prices.preserved (e:=a.operation d r) atH l.dual⟩,?_⟩
  intro k mk pos on i j same eq
  have diff : S k d ≠ S k (a.s.entry d) := by rw [l.bare _ m _ mk,on]; decide
  exact CutShear.Prices.tightSame (e:=a.operation d r) atH l.dual mk pos diff same eq

theorem clearedInside (v : a.LiveState sc) (s : a.Direct y r) (m : a.s.entry y ∈ buds)
    {k : Nat} (mk : k ∈ cs) (pos : 0 < q k)
    (hi : S k i = true) (hj : S k j = true) (eq : ParityBud.sep S q cs i j = p i + p j) :
    (a.scrub y r).shelf.M i j = a.shelf.M i j := by
  by_cases on : S k y = true
  · exact (l.cleared v s m).2 _ mk pos on _ _ (hi.trans hj.symm) eq
  apply Classical.byContradiction; intro h
  rcases scrubDiff h with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact on hj
  exact on hi

theorem turnedInside (t : a.s.Turning sc d r) (m : d ∈ buds)
    {k : Nat} (mk : k ∈ cs) (pos : 0 < q k)
    (hi : S k i = true) (hj : S k j = true) (eq : ParityBud.sep S q cs i j = p i + p j) :
    (a.swing d r).shelf.M i j = a.shelf.M i j := by
  by_cases on : S k (a.s.entry d) = true
  · exact (l.turned t m).2 _ mk pos on _ _ (hi.trans hj.symm) eq
  exact swingKeep (fun e => on ((congrArg _ e).symm.trans hi))
    (fun e => on ((congrArg _ e).symm.trans hj))

#print axioms scrubLocal
#print axioms swingLocal
#print axioms scrubReplay
#print axioms swingReplay
#print axioms pricesAt
#print axioms cleared
#print axioms turned
#print axioms clearedInside
#print axioms turnedInside
end Ledger
end ForestLine.Executable.Desk

