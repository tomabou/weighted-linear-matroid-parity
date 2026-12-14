import NextScan

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Agreement of the matrix-oriented executable search with a refreshed panel. -/
namespace HitStep
open Lean.Grind ParityGuard ParityUnits ParitySenderScan ParityExplore ParityCode

variable {F P Q : Type} [Field F] [DecidableEq F] [IntModule Q] [LE Q] [LT Q]
  [DecidableEq Q] [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]
  {u : Input F P} {p : Panel F Q}

theorem oriented (v : Valid u p) {x y : Nat} (hit : meet p = some (x,y)) :
    ∃ s t, Strong p.g s t ∧ p.M s t ≠ 0 ∧ p.g.h s + p.g.h t = 0 := by
  obtain ⟨st,edge,_⟩ := found p.atlas p.dual (dis v) hit
  obtain ⟨nz,e⟩ := (p.dual.edge x y).mp edge
  rw [ParityProgressNext.separate (fun k hk h => Bool.eq_false_iff.mpr
    (fun eq => st.1 (v.confined k hk x y h eq)))] at e
  have tight : p.g.h x + p.g.h y = 0 := by
    rw [v.initial]
    unfold ParityProgressWitness.height
    grind
  rcases nz with a|a
  · exact ⟨x,y,st,a.2.2,tight⟩
  · exact ⟨y,x,⟨Ne.symm st.1,st.2.2,st.2.1⟩,a.2.2,by grind⟩

theorem «matches» (v : Valid u p)
    (pos : ∀ i j, p.M i j ≠ 0 → p.g.pos i = true ∧ p.g.pos j = false)
    (opens : ¬ Closed p.g p.M) :
    ∃ i j, NextScan.run p.g p.M (axis p) = some (i,j) ∧ p.M i j ≠ 0 ∧
      Outside p.g i j ∧ Converging p.g i j ∧ p.graph.edge i j ∧
      ((Strong p.g i j ∧ (meet p = some (i,j) ∨ meet p = some (j,i))) ∨
       (meet p = none ∧ (discover p).isSome = true ∧ ¬ Strong p.g i j)) := by
  have live : ∀ i j, p.M i j ≠ 0 → i ∈ axis p ∧ j ∈ axis p ∧
      p.g.pos i = true ∧ p.g.pos j = false := by
    intro i j nz
    obtain ⟨mi,mj⟩ := v.support i j nz
    exact ⟨List.mem_append_left _ mi,List.mem_append_right _ mj,pos i j nz⟩
  have unique := unique_from_paths (ParityForest.paths (forest p.units))
  obtain ⟨i,j,run,nz,o,c,eq,priority⟩ := NextScan.success live unique opens
  have e := tight v o nz eq
  refine ⟨i,j,run,nz,o,c,e,?_⟩
  cases m : meet p with
  | none =>
    refine .inr ⟨rfl,?_,fun st => (missed p.atlas p.dual (dis v) v.live).mp m i j st e⟩
    cases d : discover p with
    | none => exact False.elim (opens (closed v m d))
    | some q => rfl
  | some q =>
    obtain ⟨x,y⟩ := q
    have st := priority (oriented v m)
    refine .inl ⟨st,?_⟩
    rcases (found p.atlas p.dual (dis v) m).2.2 i j st e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl rfl
    · exact .inr rfl

#print axioms oriented
#print axioms «matches»
end HitStep
