import BoardAdjust
/-!
A zero cap can force multiple instantaneous changes between ordinary
clock pulses. Neither candidates nor cap need be strictly positive for
the scan accounting itself. This lemma makes no semantic assertion that
a zero cap can be resolved by an arbitrary structural rule.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable FiveScanOuter
variable {F P : Type} [Field F] [IntModule P] [LE P] {sc : Scalars P}
  [Std.IsLinearOrder P]
namespace Sample
variable [DecidableEq F] [DecidableLE P] [OrderedAdd P] {a b : Sample F P}
  {xs : List (Sample F P)} {W : Nat}

def NextWeak (sc : Scalars P) (a b : Sample F P) :=
  (∀ t, a.cap = some t → 0 ≤ t) ∧
  ∃ δ, a.timed sc = some δ ∧ Adjust sc (a.s.tick δ) b.s

theorem weakAccepted {δ : Lex P} (capOK : ∀ t, a.cap = some t → 0 ≤ t)
    (m : a.timed sc = some δ) : 0 ≤ δ := by
  rw [timed,Desk.order_eq a.sparse a.rows a.cols] at m
  have fire := ((Desk.exactly a.sparse).mp m).1
  rcases fire with limit | ⟨i,j,c,r,_⟩
  · have := capOK _ limit; grind only
  have := c.2.1
  have ge := visible c
  grind only

theorem NextSoft.weaken (h : NextSoft sc a b) : NextWeak sc a b :=
  ⟨fun t eq => Std.le_of_lt (h.1 t eq),h.2⟩

theorem weakSpan (h : NextWeak sc a b) : Span a.shot b.shot := by
  obtain ⟨ok,δ,m,path⟩ := h
  obtain ⟨ranks,le⟩ := path.soft
  refine ⟨ranks,?_⟩
  intro x y ax ay bx by' _ _
  have lx := le x (a.perm.mem_iff.mp ax) (b.perm.mem_iff.mp bx)
  have ly := le y (a.perm.mem_iff.mp ay) (b.perm.mem_iff.mp by')
  refine ⟨δ,weakAccepted ok m,receipt m,?_⟩
  change b.s.desk.s.g.h x + b.s.desk.s.g.h y ≤
    (a.s.tick δ).desk.s.g.h x + (a.s.tick δ).desk.s.g.h y
  grind

theorem weakChain (h : Chain (NextWeak sc) xs) : Chain Span (xs.map shot) := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    cases xs with
    | nil => trivial
    | cons b ys => exact ⟨weakSpan h.1,ih h.2⟩

theorem weakTrack (axis : Within W xs) (h : Chain (NextWeak sc) xs) :
    (xs.map shot).Pairwise (fun a b => FiveScanCost.Rel (entry a) (entry b)) ∧
    FiveScanCost.Trace (List.range W) 2 ((xs.map shot).map Snapshot.task) ∧
    FiveScanCost.total ((xs.map shot).map Snapshot.task) ≤ 2*W*W + xs.length := by
  have steps := weakChain h
  refine ⟨(pairwise (fun _ _ h => h) softMore steps).imp (fun r => related r),
    softTrace (scope axis) steps,?_⟩
  simpa only [List.length_range,List.length_map] using softBound (scope axis) steps

#print axioms weakAccepted
#print axioms weakSpan
#print axioms weakChain
#print axioms weakTrack
end Sample
end BoardCalendar
