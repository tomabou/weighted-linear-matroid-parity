import FiveScanCost

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
External updates, §5.1. Counters represent the following ordered states:
0 before creation, 1 not yet positive, 2 bud of a negative unit,
3 bud after the unit becomes positive, 4 permanently positive interior,
5 or greater retired. States may be skipped. A nonpositive state need
not fix the sign of an endpoint. In particular no monotonicity of the
second endpoint's sign is required.
-/
namespace FiveScanOuter
open Lean.Grind ParityGuard FiveScan FiveScanCost

def Chain {A : Type} (R : A → A → Prop) : List A → Prop
  | [] => True
  | [_] => True
  | a::b::xs => R a b ∧ Chain R (b::xs)

theorem pairwise {A : Type} {R S : A → A → Prop}
    (one : ∀ a b, R a b → S a b)
    (more : ∀ a b c, R a b → S b c → S a c)
    {xs : List A} (h : Chain R xs) : xs.Pairwise S := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b xs =>
      have rest := ih h.2
      refine List.pairwise_cons.mpr ⟨?_,rest⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl|m
      · exact one a _ h.1
      · exact more a b c h.1 ((List.pairwise_cons.mp rest).1 c m)

variable {V K P F : Type}

structure Snapshot (V K P F : Type) where
  task : Task V K P F
  rank : V → Nat
  present : ∀ x, x ∈ task.xs ↔ 0 < rank x ∧ rank x < 5
  positive : ∀ x ∈ task.xs, task.g.role x = .plus ↔ rank x = 2 ∨ rank x = 4

def entry (a : Snapshot V K P F) : Entry V K P F :=
  ⟨a.task,fun x => if a.rank x = 2 then 0 else 1⟩

variable [IntModule P] [LE P] [DecidableLE P] [DecidableEq K] [Field F] [DecidableEq F]

structure Step (a b : Snapshot V K P F) : Prop where
  monotone : ∀ x, a.rank x ≤ b.rank x
  update : ∃ δ, 0 ≤ δ ∧ (run a.task).time = some (δ+δ) ∧
    ∀ x ∈ a.task.xs, x ∈ b.task.xs → b.task.g.h x = (advance a.task.g δ).h x

def Span (a b : Snapshot V K P F) :=
  (∀ x, a.rank x ≤ b.rank x) ∧
  ∀ x y, x ∈ a.task.xs → y ∈ a.task.xs → x ∈ b.task.xs → y ∈ b.task.xs →
    a.task.g.role x = .plus → a.rank x = b.rank x →
    ∃ δ, 0 ≤ δ ∧ (run a.task).time = some (δ+δ) ∧ b.task.g.h x + b.task.g.h y ≤
      (advance a.task.g δ).h x + (advance a.task.g δ).h y

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

omit [Field F] [DecidableEq F] [DecidableLE P] [DecidableEq K] in
theorem nonincrease (g : Frame V K P) {x y : V} (positive : g.role x = .plus)
    {δ : P} (nn : 0 ≤ δ) :
    (advance g δ).h x + (advance g δ).h y ≤ g.h x + g.h y := by
  cases r : g.role y <;> simp only [advance,move,positive,r] <;> grind

omit [OrderedAdd P] [LT P] [Std.LawfulOrderLT P] in
theorem one (a b : Snapshot V K P F) (h : Step a b) : Span a b := by
  refine ⟨h.monotone,?_⟩
  intro x y ax ay bx by' _ _
  obtain ⟨δ,nn,t,move⟩ := h.update
  exact ⟨δ,nn,t,by rw [move x ax bx,move y ay by']; grind⟩

theorem more (a b c : Snapshot V K P F) (h : Step a b) (r : Span b c) : Span a c := by
  refine ⟨fun x => Nat.le_trans (h.monotone x) (r.1 x),?_⟩
  intro x y ax ay cx cy plus same
  have live : ∀ i, i ∈ a.task.xs → i ∈ c.task.xs → i ∈ b.task.xs := by
    intro i mi ni
    have aa := (a.present i).mp mi
    have cc := (c.present i).mp ni
    exact (b.present i).mpr ⟨Nat.lt_of_lt_of_le aa.1 (h.monotone i),
      Nat.lt_of_le_of_lt (r.1 i) cc.2⟩
  have bx := live x ax cx
  have by' := live y ay cy
  have same' : b.rank x = a.rank x := by
    have := h.monotone x
    have := r.1 x
    omega
  have pos : b.task.g.role x = .plus := by
    rw [b.positive x bx,same']
    exact (a.positive x ax).mp plus
  obtain ⟨ε,nn,_,le⟩ := r.2 x y bx by' cx cy pos (same'.trans same)
  obtain ⟨δ,nonneg,t,move⟩ := h.update
  have drop := nonincrease b.task.g (y:=y) pos nn
  refine ⟨δ,nonneg,t,?_⟩
  rw [←move x ax bx,←move y ay by']
  grind

omit [OrderedAdd P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] in
theorem related {a b : Snapshot V K P F} (h : Span a b) : Rel (entry a) (entry b) := by
  intro x y aa bb tags
  obtain ⟨ax,ay,ap,_⟩ := aa
  obtain ⟨bx,by',bp,_⟩ := bb
  have pa := (a.positive x ax).mp ap
  have pb := (b.positive x bx).mp bp
  simp only [entry] at tags
  have eq : a.rank x = b.rank x := by split at tags <;> split at tags <;> omega
  obtain ⟨δ,_,t,le⟩ := h.2 x y ax ay bx by' ap eq
  exact ⟨δ,t,le⟩

theorem trace {pool : List V} {xs : List (Snapshot V K P F)}
    (axis : ∀ a ∈ xs, a.task.xs.Nodup ∧ a.task.xs ⊆ pool) (steps : Chain Step xs) :
    Trace pool 2 (xs.map Snapshot.task) := by
  refine ⟨xs.map entry,by simp [List.map_map,Function.comp_def,entry],?_,?_⟩
  · intro e me
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp me
    exact ⟨(axis a ma).1,(axis a ma).2,fun x _ _ => by simp only [entry]; split <;> decide⟩
  · apply List.pairwise_map.mpr
    exact (pairwise one more steps).imp (fun h => related h)

theorem bound {pool : List V} {xs : List (Snapshot V K P F)}
    (axis : ∀ a ∈ xs, a.task.xs.Nodup ∧ a.task.xs ⊆ pool) (steps : Chain Step xs) :
    total (xs.map Snapshot.task) ≤ 2 * pool.length * pool.length + xs.length := by
  simpa only [List.length_map] using FiveScanCost.bound (trace axis steps)

#print axioms pairwise
#print axioms nonincrease
#print axioms one
#print axioms more
#print axioms related
#print axioms trace
#print axioms bound
end FiveScanOuter
