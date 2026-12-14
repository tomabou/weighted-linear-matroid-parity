import BoardReflect
/-! The proxy and true-price views select the same deadline, including
the empty scan. Only plus and idle endpoints enter the comparison, so
even an unproved geometric boundary wall is unnecessary here. -/
namespace BoardCalendar.Log
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  RebuildLive
open ForestLine (Touch)
variable {F P : Type} [Field F] [IntModule P] {s : Log F P}
  {i j : Nat} {b : RebuildLive.State F (Lex P)}
  {δ : Lex P} {f : Nat → Lex P}
  [LE P] {sc : Scalars P} (v : s.desk.LiveState sc)
  (cov : s.Covered) (same : s.samePrice f)
include v cov same

theorem samePrice.pair (edge : s.desk.shelf.M i j ≠ 0)
    (go : Converging s.desk.s.g i j) :
    f i = s.desk.s.g.h i ∧ f j = s.desk.s.g.h j := by
  obtain ⟨a,c⟩ := v.sparse.2 _ _ edge
  have row := List.mem_append_left s.desk.shelf.cols a
  have col := List.mem_append_right s.desk.shelf.rows c
  rcases go with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩
  · exact ⟨same.sender v p,same.sender v q⟩
  · exact ⟨same.sender v p,same _ col (.inl (cov j col q))⟩
  · exact ⟨same _ row (.inl (cov i row p)),same.sender v q⟩

theorem samePrice.closure :
    Closed (s.recolor f).desk.s.g s.desk.shelf.M ↔ Closed s.desk.s.g s.desk.shelf.M := by
  constructor
  · intro h i j out go eq
    apply Classical.byContradiction
    intro nz
    obtain ⟨l,r⟩ := same.pair v cov nz go
    apply nz
    apply h i j out go
    change f i + f j = 0
    rw [l,r,eq]
  intro h i j out go eq
  apply Classical.byContradiction
  intro nz
  obtain ⟨l,r⟩ := same.pair v cov nz go
  change f i + f j = 0 at eq
  rw [l,r] at eq
  exact nz (h i j out go eq)

theorem samePrice.events (cap : Lex P → Prop) (t : Lex P) :
    Fires (s.recolor f).desk.s.g cap s.desk.shelf.M t ↔
      Fires s.desk.s.g cap s.desk.shelf.M t := by
  have positions (i j : Nat) (go : Converging s.desk.s.g i j)
      (nz : s.desk.shelf.M i j ≠ 0) :
      Candidate (s.recolor f).desk.s.g i j ∧ deadline (s.recolor f).desk.s.g i j = t ↔
      Candidate s.desk.s.g i j ∧ deadline s.desk.s.g i j = t := by
    obtain ⟨l,r⟩ := same.pair v cov nz go
    simp only [Candidate,deadline,recolor,l,r]
    rfl
  constructor
  · rintro (m|⟨i,j,e,h,nz⟩)
    · exact .inl m
    obtain ⟨u,h⟩ := (positions i j e.2.2 nz).mp ⟨e,h⟩
    exact .inr ⟨i,j,u,h,nz⟩
  rintro (m|⟨i,j,e,h,nz⟩)
  · exact .inl m
  obtain ⟨u,h⟩ := (positions i j e.2.2 nz).mpr ⟨e,h⟩
  exact .inr ⟨i,j,u,h,nz⟩

variable [DecidableEq F] [DecidableLE P] [Std.IsLinearOrder P] [OrderedAdd P]

theorem samePrice.time (cap : Option (Lex P)) :
    (s.recolor f).desk.timed cap sc = s.desk.timed cap sc := by
  have e (t : Lex P) : (s.recolor f).desk.timed cap sc = some t ↔
      s.desk.timed cap sc = some t := by
    rw [Desk.exactly (a:=(s.recolor f).desk) v.sparse,Desk.exactly v.sparse]
    change First _ _ s.desk.shelf.M _ ↔ _
    simp only [First,same.events v cov]
  cases u : (s.recolor f).desk.timed cap sc with
  | none =>
    cases z : s.desk.timed cap sc with
    | none => rfl
    | some δ =>
      have h := (e δ).mpr z
      rw [u] at h
      contradiction
  | some δ => exact ((e δ).mp u).symm

#print axioms samePrice.closure
#print axioms samePrice.events
#print axioms samePrice.time
end BoardCalendar.Log
