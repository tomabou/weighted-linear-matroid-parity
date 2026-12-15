import ReadyClip

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Exact tight edge changes between an old scan and the graph after
its dual update. No closure hypothesis is needed for these identities. -/
namespace EdgeStep
open Lean.Grind ParityExplore ParityDial ParityCode ParityBud ParityGuard
  ParityProgressNext ParityProgressWitness

variable {F P Q : Type} [Field F] [DecidableEq F] [IntModule Q] [LE Q] [LT Q]
  [DecidableEq Q] [DecidableLE Q] [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]
  {u : Input F P} {p : Panel F Q} {d : Settings Q} {r : Setup u p d} {x : Q}

def graph (_f : Fired r x) : ParityBR.Graph Nat where
  edge i j := ParityNonzero.edge (nextMatrix p d x) (X p) (Y p) i j ∧
    sep p.dual.S (r.ray.cut x) p.dual.cs i j = r.ray.vert x i + r.ray.vert x j
  pos c := ∃ k ∈ p.dual.cs, 0 < r.ray.cut x k ∧ c = (fun i => p.dual.S k i = true)

def dual (f : Fired r x) : ParityTight.Dual (graph f)
    (ParityNonzero.edge (nextMatrix p d x) (X p) (Y p)) Nat Q where
  h := r.ray.vert x
  S := p.dual.S
  q := r.ray.cut x
  cs := p.dual.cs
  nonneg := ReadyClip.nonneg f
  feasible := ReadyClip.feasible_edge f
  edge := fun _ _ => Iff.rfl
  pos := fun _ => Iff.rfl

omit [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem rev (f : Fired r x) (i j : Nat) (e : (graph f).edge i j) :
    (graph f).edge j i := by
  refine ⟨e.1.symm,?_⟩
  rw [ParityTight.sep_symm,AddCommMonoid.add_comm]
  exact e.2

theorem inner (v : Valid u p) (f : Fired r x) (i j : Nat)
    (same : p.g.block i = p.g.block j) :
    (graph f).edge i j ↔ p.graph.edge i j := by
  have a := ReadyClip.inner v f i j same
  have b := ReadyClip.inner v f j i same.symm
  rw [ParityTight.sep_symm,AddCommMonoid.add_comm,
    ParityTight.sep_symm _ p.dual.q,AddCommMonoid.add_comm (p.dual.h j)] at b
  rw [p.dual.edge]
  constructor
  · rintro ⟨(⟨cx,cy,n⟩|⟨cx,cy,n⟩),eq⟩
    · obtain ⟨nz,h⟩ := a.mp ⟨n,eq⟩
      exact ⟨.inl ⟨cx,cy,nz⟩,h⟩
    · obtain ⟨nz,h⟩ := b.mp ⟨n,eq⟩
      exact ⟨.inr ⟨cx,cy,nz⟩,h⟩
  · rintro ⟨(⟨cx,cy,n⟩|⟨cx,cy,n⟩),eq⟩
    · obtain ⟨nz,h⟩ := a.mpr ⟨n,eq⟩
      exact ⟨.inl ⟨cx,cy,nz⟩,h⟩
    · obtain ⟨nz,h⟩ := b.mpr ⟨n,eq⟩
      exact ⟨.inr ⟨cx,cy,nz⟩,h⟩

theorem outer (v : Valid u p) (f : Fired r x) (i j : Nat) (out : Outside p.g i j)
    (e : (graph f).edge i j) :
    (advance p.g x).h i + (advance p.g x).h j = 0 :=
  (ReadyClip.tight_edge v f _ _ e.1 out).mp e.2

omit [DecidableEq F] [DecidableEq Q] [DecidableLE Q]
  [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem contact (v : Valid u p) (i j : Nat) (out : Outside p.g i j) :
    sep p.dual.S p.dual.q p.dual.cs i j = p.dual.h i + p.dual.h j ↔
      p.g.h i + p.g.h j = 0 := by
  rw [ParityProgressNext.separate (fun k m hi =>
    Bool.eq_false_iff.mpr (fun hj => out (v.confined k m i j hi hj))),v.initial]
  unfold height
  grind

theorem unchanged (v : Valid u p) (_f : Fired r x) (i j : Nat)
    (tie : sep p.dual.S p.dual.q p.dual.cs i j = p.dual.h i + p.dual.h j) :
    ParityNonzero.edge (nextMatrix p d x) (X p) (Y p) i j ↔
      ParityNonzero.edge p.M (X p) (Y p) i j := by
  have keep := (ReadyClip.prefix_ok v r (x+x)).tight
  rw [←r.cuts] at keep
  have a : nextMatrix p d x i j = p.M i j := keep _ _ tie
  have b : nextMatrix p d x j i = p.M j i := keep _ _
    (by rw [ParityTight.sep_symm,AddCommMonoid.add_comm]; exact tie)
  unfold ParityNonzero.edge
  rw [a,b]

theorem constant (v : Valid u p) (f : Fired r x) (i j : Nat) (out : Outside p.g i j)
    (speed : (advance p.g x).h i + (advance p.g x).h j = p.g.h i + p.g.h j) :
    (graph f).edge i j ↔ p.graph.edge i j := by
  rw [p.dual.edge]
  constructor
  · intro e
    have eq := outer v f _ _ out e
    rw [speed] at eq
    have tie := (contact v _ _ out).mpr eq
    exact ⟨(unchanged v f _ _ tie).mp e.1,tie⟩
  · rintro ⟨h,tie⟩
    have active := (unchanged v f _ _ tie).mpr h
    exact ⟨active,(ReadyClip.tight_edge v f _ _ active out).mpr
      (speed.trans ((contact v _ _ out).mp tie))⟩

theorem mixed (v : Valid u p) (f : Fired r x) (i j : Nat) (out : Outside p.g i j)
    (si : p.g.role i = .plus) (sj : p.g.role j = .minus) :
    (graph f).edge i j ↔ p.graph.edge i j := by
  apply constant v f _ _ out
  simp only [advance,si,sj,move]
  grind

theorem positive (v : Valid u p) (f : Fired r x) (i j : Nat) (out : Outside p.g i j)
    (e : (graph f).edge i j) (old : ¬p.graph.edge i j) : 0 < p.g.h i + p.g.h j := by
  have ne : p.g.h i + p.g.h j ≠ 0 := by
    intro eq
    have tie := (contact v _ _ out).mpr eq
    exact old ((p.dual.edge _ _).mpr ⟨(unchanged v f _ _ tie).mp e.1,tie⟩)
  have df : sep p.dual.S p.dual.q p.dual.cs i j ≤ p.dual.h i + p.dual.h j := by
    rw [r.cuts]
    rcases e.1 with ⟨_,_,nz⟩|⟨_,_,nz⟩
    · exact (ReadyClip.holds v f i j nz).2.2.2.2.df
    · rw [ParityTight.sep_symm,AddCommMonoid.add_comm]
      exact (ReadyClip.holds v f j i nz).2.2.2.2.df
  rw [ParityProgressNext.separate (fun k m hi =>
    Bool.eq_false_iff.mpr (fun hj => out (v.confined k m i j hi hj)))] at df
  rw [v.initial] at ne ⊢
  unfold height at ne ⊢
  grind

theorem gain (v : Valid u p) (f : Fired r x) (i j : Nat) (out : Outside p.g i j)
    (e : (graph f).edge i j) (old : ¬p.graph.edge i j) :
    Converging p.g i j := by
  have before := positive v f _ _ out e old
  have after := outer v f _ _ out e
  have pos := f.pos
  cases si : p.g.role i <;> cases sj : p.g.role j <;>
    simp [advance,move,Converging,si,sj] at after ⊢ <;> grind

/-- New tight exterior edges are precisely the nonzero candidates
whose doubled deadline is attained on this clipped panel. -/
theorem gained_iff (v : Valid u p) (f : Fired r x) (i j : Nat) (out : Outside p.g i j) :
    ((graph f).edge i j ∧ ¬p.graph.edge i j) ↔
      ParityNonzero.edge (nextMatrix p d x) (X p) (Y p) i j ∧
      Candidate p.g i j ∧ deadline p.g i j = x+x := by
  constructor
  · rintro ⟨e,old⟩
    have conv := gain v f i j out e old
    exact ⟨e.1,⟨out,positive v f _ _ out e old,conv⟩,
      (converging_time conv).2.mpr (outer v f _ _ out e)⟩
  · rintro ⟨nz,⟨_,pos,conv⟩,time⟩
    refine ⟨⟨nz,(ReadyClip.tight_edge v f i j nz out).mpr
      ((converging_time conv).2.mp time)⟩,?_⟩
    intro old
    have eq := (contact v _ _ out).mp ((p.dual.edge _ _).mp old).2
    grind

#print axioms rev
#print axioms inner
#print axioms outer
#print axioms contact
#print axioms unchanged
#print axioms constant
#print axioms mixed
#print axioms positive
#print axioms gain
#print axioms gained_iff
end EdgeStep
