import ForestDeskState

/-!
# Deterministic detection for the bare desk

A sender is found using only a height key, even for reversed
multi-outlet units. Each eligible target gives at most one
oriented field query. The sum of the two query lists is bounded
by the number of live axes. This is a probe count, not an
implementation-cost claim about the reference list lookup.
-/
namespace ForestLine.Executable.Desk
open Lean.Grind ParityCode ParityPrice ParityGuard
variable {F P : Type} [IntModule P] [DecidableEq P] [Field F] [DecidableEq F]
  (a : Desk F P)

def sender (j : Nat) := (byList a.s.g [] a.shelf.axes).sender (-a.s.g.h j)

def pick (j : Nat) : Option (Nat × Nat) := do
  let i ← a.sender j
  if a.s.g.block i = a.s.g.block j then return ← none
  return (i,j)

def domain (r : Role) := a.shelf.axes.filter (fun j => decide (a.s.g.role j = r))

def queries (r : Role) := (a.domain r).filterMap a.pick

def test (p : Nat × Nat) : Bool :=
  if p.1 ∈ a.shelf.rows then decide (a.shelf.M p.1 p.2 ≠ 0)
  else decide (a.shelf.M p.2 p.1 ≠ 0)

def probe (r : Role) := (a.queries r).find? a.test

def meet := a.probe .plus
def discover := a.probe .idle

omit [Field F] [DecidableEq F] in
theorem linear : (a.queries .plus).length + (a.queries .idle).length ≤
    a.shelf.axes.length := by
  apply Nat.le_trans (Nat.add_le_add (List.length_filterMap_le _ _) (List.length_filterMap_le _ _))
  unfold domain
  induction a.shelf.axes with
  | nil => simp
  | cons j js ih => cases x : a.s.g.role j <;> simp [x] <;> omega

variable {a} {i j : Nat} {r : Role}

omit [IntModule P] [DecidableEq P] in
theorem contact (v : a.shelf.Sparse) : a.test (i,j) = true ↔ Touch a.shelf.M i j := by
  simp only [test,Touch]
  split
  next row =>
    rw [decide_eq_true_eq]
    exact ⟨Or.inl,fun m => m.resolve_right (fun h => Shelf.noCross v row (v.2 _ _ h).2)⟩
  next off =>
    rw [decide_eq_true_eq]
    exact ⟨Or.inr,fun m => m.resolve_left (fun h => off (v.2 _ _ h).1)⟩

omit [Field F] [DecidableEq F] in
theorem chosen (m : (i,j) ∈ a.queries r) :
    Outside a.s.g i j ∧ a.s.g.role i = .plus ∧ a.s.g.role j = r ∧
      a.s.g.h i + a.s.g.h j = 0 := by
  obtain ⟨z,h,e⟩ := List.mem_filterMap.mp m
  obtain ⟨_,role⟩ := List.mem_filter.mp h
  cases x : a.sender z with
  | none => simp [pick,x] at e
  | some y =>
    have key := List.find?_some (show a.shelf.axes.find?
      (fun i => decide (a.s.g.role i = Role.plus ∧ a.s.g.h i = -a.s.g.h z)) = some y from x)
    rw [decide_eq_true_eq] at key role
    by_cases eq : a.s.g.block y = a.s.g.block z
    · simp [pick,x,eq] at e
    simp [pick,x,eq] at e
    obtain ⟨rfl,rfl⟩ := e
    exact ⟨eq,key.1,role,by have := key.2; grind⟩

#print axioms linear
#print axioms contact
#print axioms chosen
namespace LiveState
variable [LE P] {sc : Scalars P} (v : a.LiveState sc)
include v

theorem probed (h : a.probe r = some (i,j)) :
    Outside a.s.g i j ∧ a.s.g.role i = .plus ∧ a.s.g.role j = r ∧
      a.s.g.h i + a.s.g.h j = 0 ∧ Touch a.shelf.M i j := by
  obtain ⟨o,p,q,e⟩ := chosen (a:=a) (r:=r) (List.mem_of_find?_eq_some h)
  exact ⟨o,p,q,e,(contact v.sparse).mp (List.find?_some h)⟩

theorem found (h : a.meet = some (i,j)) :
    Strong a.s.g i j ∧ a.s.g.h i + a.s.g.h j = 0 ∧ Touch a.shelf.M i j := by
  obtain ⟨o,p,q,m⟩ := v.probed (r:=.plus) h
  exact ⟨⟨o,p,q⟩,m⟩

theorem discovered (h : a.discover = some (i,j)) :
    Outside a.s.g i j ∧ a.s.g.role i = .plus ∧ a.s.g.role j = .idle ∧
      a.s.g.h i + a.s.g.h j = 0 ∧ Touch a.shelf.M i j := v.probed h

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

omit [DecidableEq F] [DecidableEq P] in
theorem injectivePrice : Unique a.s.g := by
  intro i j mi mj eq
  exact congrArg Subtype.val (ForestSidon.injective v.book.tree.model
    ((v.book.tree.data v.book.equation).singleAux (a:=⟨i,mi⟩) (b:=⟨j,mj⟩)
      (congrArg Lex.aux eq)))

theorem probes (o : Outside a.s.g i j) (mi : a.s.g.role i = .plus)
    (mj : a.s.g.role j = r) (eq : a.s.g.h i + a.s.g.h j = 0)
    (hit : Touch a.shelf.M i j) : a.probe r ≠ none := by
  have key : -a.s.g.h j = a.s.g.h i := by grind only
  have got := (covered v.injectivePrice [] a.shelf.axes (by simp)).2 i (v.live mi) mi
  have slot : a.pick j = some (i,j) := by
    unfold Outside at o
    simp [pick,sender,key,got,o]
  have m : j ∈ a.domain r := List.mem_filter.mpr
    ⟨(Shelf.places v.sparse hit).2,decide_eq_true mj⟩
  intro nom
  exact (List.find?_eq_none.mp nom) _ (List.mem_filterMap.mpr ⟨j,m,slot⟩)
    ((contact v.sparse).mpr hit)

theorem missed (e : a.meet = none) : a.s.Calm a.shelf.M :=
  fun _ _ mi mj o eq hit => v.probes o mi mj eq hit e

theorem exactMeet : a.meet = none ↔ a.s.Calm a.shelf.M := by
  refine ⟨v.missed,?_⟩
  intro q
  cases h : a.meet with
  | none => rfl
  | some p =>
    obtain ⟨i,j⟩ := p
    obtain ⟨⟨o,mi,mj⟩,eq,hit⟩ := v.found h
    exact False.elim (q i j mi mj o eq hit)

theorem closed (e : a.meet = none) (d : a.discover = none) :
    Closed a.s.g a.shelf.M := by
  intro i j o conv eq
  apply Classical.byContradiction
  intro nz
  rcases conv with l|l|l
  · exact v.missed e i j l.1 l.2 o eq (.inl nz)
  · exact v.probes o l.1 l.2 eq (.inl nz) d
  exact v.probes (Ne.symm o) l.2 l.1 (by rw [AddCommMonoid.add_comm]; exact eq) (.inr nz) d

#print axioms probed
#print axioms found
#print axioms discovered
#print axioms injectivePrice
#print axioms probes
#print axioms missed
#print axioms exactMeet
#print axioms closed
end LiveState
end ForestLine.Executable.Desk
