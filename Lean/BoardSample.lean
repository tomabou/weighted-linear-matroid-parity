import BoardCalendar
import BoardOrder
/-!
Concrete normalized fast-scan receipts. A sample can use any order
returned by physical axis compaction. All relations between arbitrarily
distant samples follow from adjacent accepted clocks and flat edits;
the tags and ranks are not inputs to the fast-scan routine.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  FiveScanOuter
variable {F P : Type} [Field F]

structure Sample (F P : Type) [Field F] where
  s : Log F P
  cap : Option (Lex P)
  R : List Nat
  C : List Nat
  rows : R.Perm s.desk.shelf.rows
  cols : C.Perm s.desk.shelf.cols
  sparse : s.desk.shelf.Sparse

namespace Sample
variable (a : Sample F P)

theorem perm : (a.R ++ a.C).Perm a.s.desk.shelf.axes := a.rows.append a.cols

def shot : Snapshot Nat Nat (Lex P) F where
  task := a.s.desk.ordered a.cap a.R a.C
  rank := a.s.rank
  present i := a.perm.mem_iff.trans ((a.s.snapshot a.cap).present i)
  positive i m := (a.s.snapshot a.cap).positive i (a.perm.mem_iff.mp m)

def Within (W : Nat) (xs : List (Sample F P)) :=
  ∀ a ∈ xs, ∀ i ∈ a.s.desk.shelf.axes, i < W

variable {xs : List (Sample F P)} {W : Nat}

theorem scope (axis : Within W xs) :
    ∀ b ∈ xs.map shot, b.task.xs.Nodup ∧ b.task.xs ⊆ List.range W := by
  intro b mb
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mb
  refine ⟨a.perm.nodup_iff.mpr a.sparse.1,?_⟩
  intro i mi
  exact List.mem_range.mpr (axis a ma i (a.perm.mem_iff.mp mi))

variable [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] [Std.IsLinearOrder P]
  [OrderedAdd P] (sc : Scalars P)
def timed := a.s.desk.orderedTime a.cap a.R a.C sc

def Join (a b : Sample F P) :=
  (∀ t, a.cap = some t → 0 < t) ∧
  ∃ δ, a.timed sc = some δ ∧ (a.s.tick δ).flat b.s

variable {a sc} {b : Sample F P} {δ : Lex P}

theorem receipt (m : a.timed sc = some δ) :
    (FiveScan.run a.shot.task).time = some (δ+δ) := by
  change (FiveScan.run (a.s.desk.ordered a.cap a.R a.C)).time = _
  rw [Desk.reorder a.sparse a.rows a.cols]
  rw [timed,Desk.order_eq a.sparse a.rows a.cols] at m
  exact Desk.receipt a.sparse m

theorem accepted (capOK : ∀ t, a.cap = some t → 0 < t) (m : a.timed sc = some δ) :
    0 < δ := by
  rw [timed,Desk.order_eq a.sparse a.rows a.cols] at m
  have fire := ((Desk.exactly a.sparse).mp m).1
  rcases fire with limit | ⟨i,j,c,r,_⟩
  · have := capOK _ limit; grind only
  have := c.2.1
  have ge := visible c
  grind only

theorem step (h : Join sc a b) : Step a.shot b.shot := by
  obtain ⟨ok,δ,m,path⟩ := h
  refine ⟨path.1,δ,Std.le_of_lt (accepted ok m),receipt m,?_⟩
  intro i mi ni
  exact path.2 i (a.perm.mem_iff.mp mi) (b.perm.mem_iff.mp ni)

theorem chronology (h : Chain (Join sc) xs) : Chain Step (xs.map shot) := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    cases xs with
    | nil => trivial
    | cons b ys => exact ⟨step h.1,ih h.2⟩

theorem relation (h : Chain (Join sc) xs) :
    (xs.map shot).Pairwise (fun a b => FiveScanCost.Rel (entry a) (entry b)) :=
  (pairwise one more (chronology h)).imp (fun r => related r)

theorem priced (axis : Within W xs) (h : Chain (Join sc) xs) :
    FiveScanCost.Trace (List.range W) 2 ((xs.map shot).map Snapshot.task) ∧
    FiveScanCost.total ((xs.map shot).map Snapshot.task) ≤ 2*W*W + xs.length := by
  refine ⟨FiveScanOuter.trace (scope axis) (chronology h),?_⟩
  simpa only [List.length_range,List.length_map] using
    FiveScanOuter.bound (scope axis) (chronology h)

#print axioms scope
#print axioms step
#print axioms chronology
#print axioms relation
#print axioms priced
end Sample
end BoardCalendar
