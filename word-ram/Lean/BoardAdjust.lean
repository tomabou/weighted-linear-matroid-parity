import BoardSoftScan
import BoardTrack
import BoardReflect

/-!
A real event may lower previously hidden ceiling prices, or change an
unseen site from idle to minus. These operations preserve all age ranks
and never increase a height. No cross-event monotonicity is assumed.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable FiveScanOuter
variable {F P : Type} [Field F] [IntModule P] [LE P] {s q z : Log F P} {a : Desk F P}
  {sc : Scalars P}

inductive Adjust (sc : Scalars P) : Log F P → Log F P → Prop where
  | edits {s q : Log F P} (path : History sc s q) : Adjust sc s q
  | thenDo {s q z : Log F P} : Adjust sc s q → Adjust sc q z → Adjust sc s z
  | lower {s : Log F P} {f : Nat → Lex P}
      (le : ∀ i ∈ s.desk.shelf.axes, f i ≤ s.desk.s.g.h i) : Adjust sc s (s.recolor f)
  | shade {s : Log F P} {a : Desk F P}
      (rows : a.shelf.rows = s.desk.shelf.rows)
      (cols : a.shelf.cols = s.desk.shelf.cols)
      (roles : ∀ i ∈ a.shelf.axes, a.s.g.role i = .plus ↔ s.desk.s.g.role i = .plus)
      (prices : ∀ i ∈ a.shelf.axes, a.s.g.h i = s.desk.s.g.h i) :
      Adjust sc s (s.rebind a)

variable [Std.IsLinearOrder P]
theorem Adjust.soft (h : Adjust sc s z) :
    (∀ i, s.rank i ≤ z.rank i) ∧
    ∀ i∈s.desk.shelf.axes, i∈z.desk.shelf.axes → z.desk.s.g.h i ≤ s.desk.s.g.h i := by
  induction h with
  | edits path =>
    exact ⟨path.flat.1,fun i m n => by rw [path.flat.2 i m n];exact Std.le_refl _⟩
  | thenDo _ _ l r =>
    refine ⟨fun i => Nat.le_trans (l.1 i) (r.1 i),?_⟩
    intro i m n
    have live := Log.middle l.1 r.1 m n
    exact Std.le_trans (r.2 i live n) (l.2 i m live)
  | lower le => exact ⟨fun _ => Nat.le_refl _,fun i m _ => le i m⟩
  | @shade s a rows cols roles prices =>
    refine ⟨?_,fun i _ h => by change a.s.g.h i ≤ _;rw [prices i h];exact Std.le_refl _⟩
    intro i
    have axes : a.shelf.axes = s.desk.shelf.axes := by unfold Shelf.axes;rw [rows,cols]
    apply Nat.le_of_eq
    by_cases hi : i∈a.shelf.axes
    · have hs : i∈s.desk.shelf.axes := axes ▸ hi
      simp only [Log.rank,Log.rebind,hs,hi,↓reduceIte,roles i hi] <;> rfl
    have no : i∉s.desk.shelf.axes := axes ▸ hi
    simp [Log.rank,Log.rebind,axes,no] <;> rfl

namespace Sample
variable [DecidableEq F] [DecidableLE P] [OrderedAdd P] {a b : Sample F P}
  {xs : List (Sample F P)} {W : Nat}

def NextSoft (sc : Scalars P) (a b : Sample F P) :=
  (∀ t, a.cap = some t → 0 < t) ∧
  ∃ δ, a.timed sc = some δ ∧ Adjust sc (a.s.tick δ) b.s

theorem Next.soften (h : Next sc a b) : NextSoft sc a b := by
  obtain ⟨ok,δ,m,path⟩ := h
  exact ⟨ok,δ,m,.edits path⟩

theorem span (h : NextSoft sc a b) : Span a.shot b.shot := by
  obtain ⟨ok,δ,m,path⟩ := h
  obtain ⟨ranks,le⟩ := path.soft
  refine ⟨ranks,?_⟩
  intro x y ax ay bx by' _ _
  have lx := le x (a.perm.mem_iff.mp ax) (b.perm.mem_iff.mp bx)
  have ly := le y (a.perm.mem_iff.mp ay) (b.perm.mem_iff.mp by')
  refine ⟨δ,Std.le_of_lt (accepted ok m),receipt m,?_⟩
  change b.s.desk.s.g.h x + b.s.desk.s.g.h y ≤
    (a.s.tick δ).desk.s.g.h x + (a.s.tick δ).desk.s.g.h y
  grind

theorem softChain (h : Chain (NextSoft sc) xs) : Chain Span (xs.map shot) := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    cases xs with
    | nil => trivial
    | cons b ys => exact ⟨span h.1,ih h.2⟩

theorem softTrack (axis : Within W xs) (h : Chain (NextSoft sc) xs) :
    (xs.map shot).Pairwise (fun a b => FiveScanCost.Rel (entry a) (entry b)) ∧
    FiveScanCost.Trace (List.range W) 2 ((xs.map shot).map Snapshot.task) ∧
    FiveScanCost.total ((xs.map shot).map Snapshot.task) ≤ 2*W*W + xs.length := by
  have steps := softChain h
  refine ⟨(pairwise (fun _ _ h => h) softMore steps).imp (fun r => related r),
    softTrace (scope axis) steps,?_⟩
  simpa only [List.length_range,List.length_map] using softBound (scope axis) steps

#print axioms Adjust.soft
#print axioms span
#print axioms softChain
#print axioms softTrack
end Sample
end BoardCalendar
