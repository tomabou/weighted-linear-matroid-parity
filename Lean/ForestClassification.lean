import ForestUpdate

/-! Exact old-label, candidate, price and gate classifications after
the dictionary edit. These identities also give a direct description
of every newly enabled point in a reversed multi-port block. -/
namespace ForestLine.Executable.Book.Plan
open Lean.Grind ParityPrice ParityCode ParityGuard
variable {P : Type} [IntModule P] [LE P] {s : Book P} {c : Cutout}
  {t d i j k r : Nat} {sc : Scalars P}
  (a : s.Plan c t d)
include a

omit [LE P] in
theorem away (out : ¬s.activeKey c k) : k ≠ s.tipKey c :=
  fun e => out (e ▸ a.tip)

omit [LE P] in
theorem keyTest (i : Nat) :
    c.fuse s.g.block i = s.tipKey c ↔ s.activeKey c (s.g.block i) := by
  change (if s.activeKey c (s.g.block i) then s.tipKey c else s.g.block i) = _ ↔ _
  by_cases m : s.activeKey c (s.g.block i)
  · rw [ite_eq_left m]; exact iff_of_true rfl m
  rw [ite_eq_right m]; exact iff_of_false (a.away m) m

omit [LE P] in
theorem keyOther (out : ¬s.activeKey c k) (i : Nat) :
    c.fuse s.g.block i = k ↔ s.g.block i = k := by
  change (if s.activeKey c (s.g.block i) then s.tipKey c else s.g.block i) = _ ↔ _
  split
  next h => exact iff_of_false (a.away out).symm (fun e => out (e ▸ h))
  rfl

theorem ownLeader (i : Nat) :
    (s.fold c t d).Own (s.tipKey c) i ↔ s.activeKey c (s.owner i) := by
  change (if s.activeKey c (s.owner i) then s.tipKey c else s.owner i) = _ ↔ _
  split
  next m => exact iff_of_true rfl m
  next m => exact iff_of_false (a.away m) m

theorem ownOld (out : ¬s.activeKey c k) (i : Nat) :
    (s.fold c t d).Own k i ↔ s.Own k i := by
  change (if s.activeKey c (s.owner i) then s.tipKey c else s.owner i) = k ↔ s.owner i = k
  split
  next h => exact iff_of_false (a.away out).symm (fun e => out (e ▸ h))
  rfl

theorem atLeader (h : s.Catalogue sc) (i : Nat) :
    (s.fold c t d).At (s.tipKey c) i ↔ s.keep c i := by
  constructor
  · rintro ⟨m,e⟩
    rw [a.oldKey (a.oldCandidate h m),a.keyTest] at e
    exact ((a.plus h i).mp m).elim id (fun p => a.keptPlus h p e)
  intro v
  exact ⟨(a.plus h i).mpr (.inl v),(a.oldKey v.1).trans ((a.keyTest i).mpr v.2.1)⟩

theorem atOld (h : s.Catalogue sc) (out : ¬s.activeKey c k) (i : Nat) :
    (s.fold c t d).At k i ↔ s.At k i := by
  constructor
  · rintro ⟨m,e⟩
    rw [a.oldKey (a.oldCandidate h m),a.keyOther out] at e
    exact ⟨((a.plus h i).mp m).resolve_left (fun n => out (e ▸ n.2.1)),e⟩
  rintro ⟨v,e⟩
  exact ⟨a.retained h v,(a.oldKey (h.candidate v)).trans ((a.keyOther out i).mpr e)⟩

theorem named (e : i ≠ d) :
    (s.fold c t d).candidate i = true ↔
      s.keep c i ∨ (s.candidate i = true ∧ ¬s.activeKey c (s.g.block i)) := by
  have free := a.free
  change (if i = d then (s.before c).isSome else s.kept c i) = true ↔ _
  rw [ite_eq_right e,kept]
  split
  next m => simp [m]
  next m => simp [keep,m]

theorem leaderPorts (i : Nat) :
    (s.fold c t d).Exposed (s.tipKey c) i ↔
      s.keep c i ∨ (s.before c ≠ none ∧ i = d) := by
  by_cases e : i = d
  · subst i
    have no : ¬s.keep c d := fun m => (a.off m.1).2 rfl
    cases e : s.before c <;> simp [Exposed,fold,no,e]
  rw [Exposed,a.named e]
  constructor
  · rintro ⟨v,eq⟩
    left
    exact v.resolve_right (fun z => z.2 ((a.keyTest i).mp ((a.oldKey z.1).symm.trans eq)))
  intro v
  have u := v.resolve_right (fun w => e w.2)
  exact ⟨.inl u,(a.oldKey u.1).trans ((a.keyTest i).mpr u.2.1)⟩

theorem oldPorts (out : ¬s.activeKey c k) (i : Nat) :
    (s.fold c t d).Exposed k i ↔ s.Exposed k i := by
  by_cases e : i = d
  · subst i
    have ne := a.away out
    simp [Exposed,fold,a.free.2.1,ne.symm]
  rw [Exposed,a.named e]
  constructor
  · rintro ⟨v,eq⟩
    have m := v.elim (fun z => z.1) (fun z => z.1)
    exact ⟨m,(a.keyOther out i).mp ((a.oldKey m).symm.trans eq)⟩
  rintro ⟨m,eq⟩
  exact ⟨.inr ⟨m,fun z => out (eq ▸ z)⟩,(a.oldKey m).trans ((a.keyOther out i).mpr eq)⟩

theorem remains (m : (s.fold c t d).g.role i = .plus) (h : s.Catalogue sc) :
    (s.fold c t d).g.block i = s.tipKey c ∨ ¬s.activeKey c ((s.fold c t d).g.block i) := by
  rw [a.oldKey (a.oldCandidate h m)]
  by_cases u : s.activeKey c (s.g.block i)
  · exact .inl ((a.keyTest i).mpr u)
  rw [Cutout.fuse,ite_eq_right (show s.g.block i ∉ c.keys s.g.block from u)]
  exact .inr u

#print axioms away
#print axioms keyTest
#print axioms keyOther
#print axioms ownLeader
#print axioms ownOld
#print axioms atLeader
#print axioms atOld
#print axioms named
#print axioms leaderPorts
#print axioms oldPorts
#print axioms remains

end ForestLine.Executable.Book.Plan
