import BoardFast
/-!
A phase ledger with no guesses about endpoint periods. The two bits
mean 'has been allocated' and 'has crossed from a reversible bud to a
permanent unit'. They are derived by updates. A retired name must not
be recycled inside this phase. Physical-address reuse therefore needs
a separately versioned *logical* name.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  FiveScanOuter
variable {F P : Type} {a b : Desk F P} {x y i k W : Nat} {δ : Lex P}

structure Log (F P : Type) where
  desk : Desk F P
  used : Nat → Bool
  finalStage : Nat → Bool

def init (a : Desk F P) : Log F P := ⟨a,fun _ => false,fun _ => false⟩

namespace Log
variable (s : Log F P) (b : Desk F P) (permanent : Nat → Bool)

def rank (x : Nat) :=
  if x ∈ s.desk.shelf.axes then
    (if s.finalStage x then 3 else 1) + (if s.desk.s.g.role x = .plus then 1 else 0)
  else if s.used x then 5 else 0

def snapshot (cap : Option (Lex P)) : Snapshot Nat Nat (Lex P) F where
  task := s.desk.task cap
  rank := s.rank
  present := by
    intro i
    change i ∈ s.desk.shelf.axes ↔ _
    by_cases m : i ∈ s.desk.shelf.axes
    · simp only [rank,m,↓reduceIte]; split <;> split <;> decide
    simp only [rank,m,↓reduceIte]; split <;> decide
  positive := by
    intro i m
    change i ∈ s.desk.shelf.axes at m
    change s.desk.s.g.role i = .plus ↔ _
    simp only [rank,m,↓reduceIte]
    split <;> split <;> grind only

def enter : Log F P where
  desk := b
  used i := s.used i || decide (i ∈ s.desk.shelf.axes)
  finalStage i := s.finalStage i || permanent i

structure Legal : Prop where
  fresh : ∀ i ∈ b.shelf.axes, i ∉ s.desk.shelf.axes → s.used i = false
  change : ∀ i ∈ s.desk.shelf.axes, i ∈ b.shelf.axes → s.desk.s.g.role i = .plus →
    b.s.g.role i = .plus ∨ (s.finalStage i = false ∧ permanent i = true)
  flat : ∀ i ∈ s.desk.shelf.axes, i ∈ b.shelf.axes → b.s.g.h i = s.desk.s.g.h i

def flat (s q : Log F P) :=
  (∀ x, s.rank x ≤ q.rank x) ∧
  ∀ x ∈ s.desk.shelf.axes, x ∈ q.desk.shelf.axes → q.desk.s.g.h x = s.desk.s.g.h x

variable {s b permanent} {q z : Log F P}

theorem Legal.flatStep (h : s.Legal b permanent) : s.flat (s.enter b permanent) := by
  refine ⟨?_,h.flat⟩
  intro i
  by_cases old : i ∈ s.desk.shelf.axes
  · by_cases new : i ∈ b.shelf.axes
    · have law := h.change i old new
      simp only [rank,enter,old,new,↓reduceIte,Bool.or_eq_true]
      grind
    simp only [rank,enter,old,ite_eq_right new,↓reduceIte,decide_true,Bool.or_true]
    split <;> split <;> decide
  by_cases new : i ∈ b.shelf.axes
  · simp only [rank,enter,ite_eq_right old,new,h.fresh _ new old,↓reduceIte,
      Bool.false_eq_true,Nat.zero_le]
  simp [rank,enter,old,new]

theorem flat.refl (s : Log F P) : s.flat s := ⟨fun _ => Nat.le_refl _,fun _ _ _ => rfl⟩

theorem middle (left : ∀ x, s.rank x ≤ q.rank x) (right : ∀ x, q.rank x ≤ z.rank x)
    (ox : i ∈ s.desk.shelf.axes) (nz : i ∈ z.desk.shelf.axes) : i ∈ q.desk.shelf.axes := by
  apply ((q.snapshot none).present i).mpr
  exact ⟨Nat.lt_of_lt_of_le (((s.snapshot none).present i).mp ox).1 (left i),
    Nat.lt_of_le_of_lt (right i) (((z.snapshot none).present i).mp nz).2⟩

theorem flat.trans (l : s.flat q) (r : q.flat z) : s.flat z := by
  refine ⟨fun i => Nat.le_trans (l.1 i) (r.1 i),?_⟩
  intro i m n
  have live := middle l.1 r.1 m n
  exact (r.2 i live n).trans (l.2 i m live)

variable [IntModule P]
def tick (s : Log F P) (δ : Lex P) : Log F P := {s with desk := s.desk.bump δ}

theorem tickRank (s : Log F P) (δ : Lex P) (i : Nat) : (s.tick δ).rank i = s.rank i := rfl

variable [Field F] [DecidableEq F] [LE P] [DecidableLE P] [Std.IsLinearOrder P]
  [OrderedAdd P] {sc : Scalars P} {cap later : Option (Lex P)}

theorem step (sp : s.desk.shelf.Sparse) (p : 0 ≤ δ)
    (m : s.desk.timed cap sc = some δ) (path : (s.tick δ).flat q) :
    Step (s.snapshot cap) (q.snapshot later) :=
  ⟨path.1,δ,p,Desk.receipt sp m,path.2⟩

#print axioms snapshot
#print axioms Legal.flatStep
#print axioms flat.trans
#print axioms step
end Log
end BoardCalendar
