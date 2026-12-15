import ParityImmRun

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A fired dial supplies the support, dual feasibility, and exterior
tightness identity of its next panel before any new forest is chosen. -/
namespace ReadyClip
open Lean.Grind ParityExplore ParityDial ParityCode ParityBud ParityGuard
  ParityProgressNext ParityProgressRun ParityProgressStep ParityProgressWitness
variable {F P Q : Type} [Field F] [DecidableEq F] [IntModule Q] [LE Q] [LT Q]
  [DecidableEq Q] [DecidableLE Q] [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]
  {u : Input F P} {p : Panel F Q} {d : Settings Q} {r : Setup u p d} {x : Q}

theorem prefix_ok (v : Valid u p) (r : Setup u p d) (y : Q) :
    ParityClip.Preserved r.ray (X p) (Y p) p.M (clip p.g p.M d.buds p.pts y) := by
  have initial := v.initial
  rw [r.cuts] at initial
  have df : ∀ i j, p.M i j ≠ 0 →
      sep p.dual.S p.dual.q (d.ds++d.us++d.zs) i j ≤ p.dual.h i + p.dual.h j := by
    intro i j nz
    rw [← r.cuts]
    obtain ⟨a,b⟩ := v.support i j nz
    exact p.dual.feasible i j (.inl ⟨a,b,nz⟩)
  exact ParityClip.partial_run r.geom initial (ParityClip.base r.geom df)
    (fun _ m => ParityClip.plan m) y

theorem holds (v : Valid u p) (_f : Fired r x) :
    ParityClip.Holds r.ray (X p) (Y p) (nextMatrix p d x) :=
  (prefix_ok v r (x+x)).holds

theorem tight (v : Valid u p) (f : Fired r x) (i j : Nat)
    (nz : nextMatrix p d x i j ≠ 0) (out : Outside p.g i j) :
    sep p.dual.S (r.ray.cut x) p.dual.cs i j = r.ray.vert x i + r.ray.vert x j ↔
      (advance p.g x).h i + (advance p.g x).h j = 0 := by
  obtain ⟨vi,vj⟩ := (holds v f i j nz).2.2.2.2.contact out
  rw [ParityProgressNext.separate (fun k m hi =>
    Bool.eq_false_iff.mpr (fun hj => out (v.confined k m i j hi hj)))]
  have si := r.ray.speed x f.pos i
  have sj := r.ray.speed x f.pos j
  rw [←r.cuts,vi] at si
  rw [←r.cuts,vj] at sj
  simp only [advance,←si,←sj,height]
  grind

omit [DecidableEq F] [DecidableEq Q] [DecidableLE Q] [Std.IsLinearOrder Q]
  [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem history_safe {b c : ParityProgressEdit.Board Nat Nat F Q} {S : Nat → Nat → Bool}
    {G : List (Nat × Nat)} {B : List Nat} {t : Nat → Nat × Nat} {v : Nat} {role : Role}
    (edits : History G B S t v b c [none,some role]) : ParityProgressRun.safe S c := by
  cases edits with
  | next _ rest =>
    cases rest with
    | next event tail =>
      cases event with
      | dual shift =>
        cases tail
        exact shift.valid

omit [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem safe (f : Fired r x) :
    (∀ k ∈ p.dual.cs, 0 ≤ r.ray.cut x k) ∧
    ∀ i j, nextMatrix p d x i j ≠ 0 →
      sep p.dual.S (r.ray.cut x) p.dual.cs i j ≤ r.ray.vert x i + r.ray.vert x j := by
  rw [r.cuts]
  exact history_safe (f.edits 0 [] [])

omit [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem nonneg (f : Fired r x) : ∀ k ∈ p.dual.cs, 0 ≤ r.ray.cut x k :=
  (safe f).1

omit [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem feasible (f : Fired r x) (i j : Nat) (nz : nextMatrix p d x i j ≠ 0) :
    sep p.dual.S (r.ray.cut x) p.dual.cs i j ≤ r.ray.vert x i + r.ray.vert x j :=
  (safe f).2 i j nz

omit [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem feasible_edge (f : Fired r x) (i j : Nat)
    (e : ParityNonzero.edge (nextMatrix p d x) (X p) (Y p) i j) :
    sep p.dual.S (r.ray.cut x) p.dual.cs i j ≤ r.ray.vert x i + r.ray.vert x j := by
  rcases e with ⟨_,_,nz⟩|⟨_,_,nz⟩
  · exact feasible f i j nz
  · rw [ParityTight.sep_symm,AddCommMonoid.add_comm]
    exact feasible f j i nz

theorem tight_edge (v : Valid u p) (f : Fired r x) (i j : Nat)
    (e : ParityNonzero.edge (nextMatrix p d x) (X p) (Y p) i j)
    (out : Outside p.g i j) :
    sep p.dual.S (r.ray.cut x) p.dual.cs i j = r.ray.vert x i + r.ray.vert x j ↔
      (advance p.g x).h i + (advance p.g x).h j = 0 := by
  rcases e with ⟨_,_,nz⟩|⟨_,_,nz⟩
  · exact tight v f i j nz out
  · rw [ParityTight.sep_symm,AddCommMonoid.add_comm,tight v f j i nz (Ne.symm out),
      AddCommMonoid.add_comm]

/-- No new internal tight edge can appear. Every original internal
tight edge keeps its value as well as its slack. -/
theorem inner (v : Valid u p) (f : Fired r x) (i j : Nat)
    (same : p.g.block i = p.g.block j) :
    (nextMatrix p d x i j ≠ 0 ∧
      sep p.dual.S (r.ray.cut x) p.dual.cs i j = r.ray.vert x i + r.ray.vert x j) ↔
    (p.M i j ≠ 0 ∧ sep p.dual.S p.dual.q p.dual.cs i j = p.dual.h i + p.dual.h j) := by
  have keep : sep p.dual.S p.dual.q p.dual.cs i j = p.dual.h i + p.dual.h j →
      nextMatrix p d x i j = p.M i j := by
    rw [r.cuts]
    exact (prefix_ok v r (x+x)).tight i j
  have bal (nz : nextMatrix p d x i j ≠ 0) :
      r.ray.vert x i + r.ray.vert x j - sep p.dual.S (r.ray.cut x) p.dual.cs i j =
      p.dual.h i + p.dual.h j - sep p.dual.S p.dual.q p.dual.cs i j := by
    rw [r.cuts]
    exact (holds v f i j nz).2.2.2.2.internal x f.pos (fun ne => ne same)
  constructor
  · rintro ⟨nz,eq⟩
    have := bal nz
    grind
  · rintro ⟨nz,eq⟩
    have new : nextMatrix p d x i j ≠ 0 := by rw [keep eq]; exact nz
    have := bal new
    exact ⟨new,by grind⟩

#print axioms prefix_ok
#print axioms holds
#print axioms tight
#print axioms history_safe
#print axioms safe
#print axioms nonneg
#print axioms feasible
#print axioms feasible_edge
#print axioms tight_edge
#print axioms inner
end ReadyClip
