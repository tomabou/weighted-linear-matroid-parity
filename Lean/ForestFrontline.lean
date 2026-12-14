import ForestStanding
/-!
# Index-driven same-price transition on an arbitrary mixed desk

The only stored data beyond the desk are the active-bud directory
and the dormant roster at each idle address. Ground representation
tracks the *same* fixed real matrix, basis and inverse witness.
-/
namespace ForestLine.Executable
open Lean.Grind ParityPrice ParityCode ParityGuard ParityUnits ParitySenderTrack
variable {R F P : Type}

structure Frontline (F P : Type) where
  desk : Desk F P
  mark : Nat → Option Nat
  pool : Nat → Roster

namespace Frontline
variable {s t : Frontline F P} {i j : Nat}
  [Field F] [IntModule P] [LE P] {sc : Scalars P}
  {A : R → Nat → F} {rs : List R} {xs : List Nat}

structure Ready (s : Frontline F P) (sc : Scalars P) (A : R → Nat → F)
    (rs : List R) (xs : List Nat) : Prop where
  live : s.desk.LiveState sc
  side : s.desk.Oriented
  table : s.desk.shelf.Grounded A rs xs
  active : s.desk.Facing sc s.mark
  rest : s.desk.Sleeping sc s.mark s.pool

def width (s : Frontline F P) := s.desk.shelf.axes.length

def joining (s : Frontline F P) (i j : Nat) : Frontline F P :=
  let z := s.desk.resolve s.mark i j
  ⟨z.1,z.2,s.pool⟩

def rising (s : Frontline F P) (i j : Nat) : Frontline F P :=
  ⟨s.desk.wake (s.pool j) i j,s.mark,s.pool⟩

theorem foldSize {c : Cutout} {a : Desk F P} {t d : Nat} :
    (a.clip c t d).shelf.axes.length ≤ a.shelf.axes.length + 2 := by
  let e := a.tag c t d
  change (a.shelf.applyClip e).axes.length ≤ _
  have s := a.shelf.sizes e
  have p := a.shelf.basis e
  simp only [Shelf.axes,Shelf.rows,Shelf.cols,List.length_append,p.1,p.2,s.1,s.2]
  cases e.stem <;> simp <;> omega

theorem joinSize (s : Frontline F P) (i j : Nat) :
    (s.joining i j).width ≤ s.width + 2 := by
  let c := s.desk.indexedFork i j
  change ((s.desk.route s.mark c).apply s.desk c s.desk.vacant
    (s.desk.vacant+1)).shelf.axes.length ≤ _ + 2
  cases s.desk.route s.mark c with
  | fuse => exact foldSize
  | swing => exact Nat.le_add_right _ _
  | scrub => exact Nat.le_add_right _ _

variable [DecidableEq F] [DecidableEq P]

def next (s : Frontline F P) : Option (Frontline F P) :=
  match s.desk.meet with
  | some (i,j) =>
    if s.desk.ancestorAt i = s.desk.ancestorAt j then some (s.joining i j) else none
  | none =>
    match s.desk.discover with
    | some (i,j) => some (s.rising i j)
    | none => none

def spent (s : Frontline F P) := (s.desk.queries .plus).length + (s.desk.queries .idle).length

omit [LE P] [Field F] [DecidableEq F] in
theorem charge (s : Frontline F P) : s.spent ≤ s.width := s.desk.linear

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

def Stopped (v : s.Ready sc A rs xs) :=
  (s.desk.meet = none ∧ s.desk.discover = none ∧ Closed s.desk.s.g s.desk.shelf.M) ∨
  ∃ i j, s.desk.meet = some (i,j) ∧ s.desk.ancestorAt i ≠ s.desk.ancestorAt j ∧
    root v.live.family i ≠ root v.live.family j

namespace Ready
variable (v : s.Ready sc A rs xs)
include v

theorem joined (h : s.desk.meet = some (i,j))
    (same : s.desk.ancestorAt i = s.desk.ancestorAt j) :
    (s.joining i j).Ready sc A rs xs ∧ (s.joining i j).desk.quota < s.desk.quota := by
  have f := v.live.forkRead h same
  have response := v.live.routed v.active h f
  obtain ⟨live,side,_,drop⟩ := v.live.resolved v.side v.active h same
  exact ⟨⟨live,side,response.grounded v.live v.side v.table (s.desk.fresh _),
    v.live.facing v.active h same,
    v.rest.applied (e:=s.desk.route s.mark (s.desk.indexedFork i j))
      v.live f (s.desk.fresh _)⟩,drop⟩

theorem rose (no : s.desk.meet = none) (yes : s.desk.discover = some (i,j)) :
    (s.rising i j).Ready sc A rs xs ∧ (s.rising i j).desk.quota < s.desk.quota := by
  obtain ⟨live,awake,rest,drop⟩ := v.live.awake v.rest v.active no yes
  exact ⟨⟨live,v.side,v.table,awake,rest⟩,drop⟩

theorem step (e : s.next = some t) :
    t.Ready sc A rs xs ∧ t.desk.quota < s.desk.quota ∧ t.width ≤ s.width + 2 := by
  unfold next at e
  cases h : s.desk.meet with
  | none =>
    rw [h] at e
    cases q : s.desk.discover with
    | none => simp [q] at e
    | some p =>
      obtain ⟨i,j⟩ := p
      simp only [q,Option.some.injEq] at e
      subst t
      obtain ⟨w,drop⟩ := v.rose h q
      exact ⟨w,drop,Nat.le_add_right _ _⟩
  | some p =>
    obtain ⟨i,j⟩ := p
    rw [h] at e
    by_cases same : s.desk.ancestorAt i = s.desk.ancestorAt j
    · simp only [ite_eq_left same,Option.some.injEq] at e
      subst t
      obtain ⟨w,drop⟩ := v.joined h same
      exact ⟨w,drop,s.joinSize i j⟩
    simp [same] at e

theorem halt (e : s.next = none) : Stopped v := by
  unfold next at e
  cases h : s.desk.meet with
  | none =>
    rw [h] at e
    cases q : s.desk.discover with
    | none => exact .inl ⟨h,q,v.live.closed h q⟩
    | some p => simp [q] at e
  | some p =>
    obtain ⟨i,j⟩ := p
    rw [h] at e
    by_cases same : s.desk.ancestorAt i = s.desk.ancestorAt j
    · simp [same] at e
    exact .inr ⟨i,j,h,same,v.live.splitRead h same⟩

#print axioms foldSize
#print axioms joinSize
#print axioms charge
#print axioms joined
#print axioms rose
#print axioms step
#print axioms halt
end Ready
end Frontline
end ForestLine.Executable
