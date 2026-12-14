import FiveScanOuter

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Internal reconstruction, §5.2. Each protected endpoint carries the list
of still pending old ancestor prices, innermost first. Its local height
when active is its global height plus their sum. The list is retained
across unrelated branches, and a completed parent can be removed.
No budget is restarted at a parent change.
-/
namespace FiveScanInner
open Lean.Grind ParityGuard FiveScan FiveScanCost
open FiveScanOuter (Chain pairwise)
variable {V K P F : Type} [IntModule P] [LE P]

/-- Dropping a prefix of nonnegative ancestor charges. -/
inductive Drops : List P → List P → Prop where
  | keep (xs : List P) : Drops xs xs
  | drop {q : P} {xs ys : List P} : 0 ≤ q → Drops xs ys → Drops (q::xs) ys

def InPlay (a : Task V K P F) (x : V) := x ∈ a.xs ∧ a.g.role x = .plus

/-- rank 0 before protection, 1 protected, 2 or greater retired.
Only protected endpoints can be active, including a disappearing tip. -/
structure Snapshot (V K P F : Type) [IntModule P] where
  task : Task V K P F
  rank : V → Nat
  global : V → P
  pending : V → List P
  noIdle : ∀ x ∈ task.xs, task.g.role x ≠ .idle
  held : ∀ x, InPlay task x → rank x = 1
  localPrice : ∀ x, InPlay task x → task.g.h x = global x + (pending x).sum

def entry (a : Snapshot V K P F) : Entry V K P F := ⟨a.task,fun _ => 0⟩
def value (a : Snapshot V K P F) (x : V) := a.global x + (a.pending x).sum

variable [DecidableLE P] [DecidableEq K] [Field F] [DecidableEq F]

/-- Upon a price update, protected survivors keep their global price.
The current old parent loses δ. The remaining ancestor list is unchanged
up to deletion of a nonnegative prefix. -/
structure Step (a b : Snapshot V K P F) : Prop where
  monotone : ∀ x, a.rank x ≤ b.rank x
  update : ∃ δ, 0 ≤ δ ∧ (run a.task).time = some (δ+δ) ∧
    ∀ x, a.rank x = 1 → b.rank x = 1 →
      b.global x = a.global x ∧
      (InPlay a.task x →
        ∃ q tail, a.pending x = q::tail ∧ Drops ((q-δ)::tail) (b.pending x)) ∧
      (¬ InPlay a.task x → Drops (a.pending x) (b.pending x))

def Span (a b : Snapshot V K P F) :=
  (∀ x, a.rank x ≤ b.rank x) ∧
  ∃ δ, (run a.task).time = some (δ+δ) ∧
    ∀ x, a.rank x = 1 → b.rank x = 1 →
      value b x ≤ value a x ∧ (InPlay a.task x → value b x ≤ value a x - δ)

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

omit [DecidableLE P] [DecidableEq K] [Field F] [DecidableEq F] in
theorem dropping {a b : List P} (h : Drops a b) : b.sum ≤ a.sum := by
  induction h with
  | keep => grind
  | drop _ _ ih => rw [List.sum_cons]; grind

theorem one (a b : Snapshot V K P F) (h : Step a b) : Span a b := by
  obtain ⟨δ,nn,t,step⟩ := h.update
  refine ⟨h.monotone,δ,t,?_⟩
  intro x ax bx
  obtain ⟨same,active,other⟩ := step x ax bx
  unfold value
  rw [same]
  by_cases p : InPlay a.task x
  · obtain ⟨q,tail,old,d⟩ := active p
    have le := dropping d
    rw [List.sum_cons] at le
    rw [old,List.sum_cons]
    grind
  · have := dropping (other p)
    grind

theorem more (a b c : Snapshot V K P F) (h : Step a b) (r : Span b c) : Span a c := by
  obtain ⟨inc,δ,t,first⟩ := one a b h
  obtain ⟨later,_,_,second⟩ := r
  refine ⟨fun x => Nat.le_trans (inc x) (later x),δ,t,?_⟩
  intro x ax cx
  have bx : b.rank x = 1 := by have := inc x; have := later x; omega
  have ub := (second x bx cx).1
  have lb := first x ax bx
  grind

theorem related {a b : Snapshot V K P F} (h : Span a b) : Rel (entry a) (entry b) := by
  intro x y aa bb _
  obtain ⟨ax,ay,px,py⟩ := aa
  obtain ⟨bx,by',qx,qy⟩ := bb
  have l : InPlay a.task x := ⟨ax,px⟩
  have r : InPlay a.task y := ⟨ay,py.resolve_right (a.noIdle y ay)⟩
  have l' : InPlay b.task x := ⟨bx,qx⟩
  have r' : InPlay b.task y := ⟨by',qy.resolve_right (b.noIdle y by')⟩
  obtain ⟨_,δ,t,step⟩ := h
  have sx := (step x (a.held x l) (b.held x l')).2 l
  have sy := (step y (a.held y r) (b.held y r')).2 r
  have lx : a.task.g.h x = value a x := a.localPrice x l
  have ly : a.task.g.h y = value a y := a.localPrice y r
  have rx : b.task.g.h x = value b x := b.localPrice x l'
  have ry : b.task.g.h y = value b y := b.localPrice y r'
  refine ⟨δ,t,?_⟩
  change b.task.g.h x + b.task.g.h y ≤ (advance a.task.g δ).h x + (advance a.task.g δ).h y
  simp only [advance,move,l.2,r.2,lx,ly,rx,ry]
  grind

theorem trace {pool : List V} {xs : List (Snapshot V K P F)}
    (axis : ∀ a ∈ xs, a.task.xs.Nodup ∧ a.task.xs ⊆ pool) (steps : Chain Step xs) :
    Trace pool 1 (xs.map Snapshot.task) := by
  refine ⟨xs.map entry,by simp [List.map_map,Function.comp_def,entry],?_,?_⟩
  · intro e me
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp me
    exact ⟨(axis a ma).1,(axis a ma).2,fun _ _ _ => Nat.zero_lt_one⟩
  · apply List.pairwise_map.mpr
    exact (pairwise one more steps).imp (fun h => related h)

theorem bound {pool : List V} {xs : List (Snapshot V K P F)}
    (axis : ∀ a ∈ xs, a.task.xs.Nodup ∧ a.task.xs ⊆ pool) (steps : Chain Step xs) :
    total (xs.map Snapshot.task) ≤ pool.length * pool.length + xs.length := by
  simpa only [List.length_map,Nat.one_mul] using FiveScanCost.bound (trace axis steps)

#print axioms dropping
#print axioms one
#print axioms more
#print axioms related
#print axioms trace
#print axioms bound
end FiveScanInner
