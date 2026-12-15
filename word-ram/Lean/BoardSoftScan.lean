import FiveScanOuter
/-!
Permit hidden price reductions while keeping the two-ticket tariff. The
actual directed candidate charge uses only inequalities on receiver sums
on the interval in which a sender has retained a rank. Exact equality of
every hidden price is unnecessary.
-/
namespace FiveScanOuter
open Lean.Grind ParityGuard FiveScan FiveScanCost
variable {V K P F : Type}
variable [IntModule P] [LE P] [DecidableLE P] [DecidableEq K] [Field F] [DecidableEq F]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem softMore (a b c : Snapshot V K P F) (h : Span a b) (r : Span b c) : Span a c := by
  refine ⟨fun x => Nat.le_trans (h.1 x) (r.1 x),?_⟩
  intro x y ax ay cx cy plus same
  have live : ∀ i, i ∈ a.task.xs → i ∈ c.task.xs → i ∈ b.task.xs := by
    intro i mi ni
    have aa := (a.present i).mp mi
    have cc := (c.present i).mp ni
    exact (b.present i).mpr ⟨Nat.lt_of_lt_of_le aa.1 (h.1 i),
      Nat.lt_of_le_of_lt (r.1 i) cc.2⟩
  have bx := live x ax cx
  have by' := live y ay cy
  have same' : b.rank x = a.rank x := by
    have := h.1 x
    have := r.1 x
    omega
  have pos : b.task.g.role x = .plus := by
    rw [b.positive x bx,same']
    exact (a.positive x ax).mp plus
  obtain ⟨ε,nn,_,le⟩ := r.2 x y bx by' cx cy pos (same'.trans same)
  obtain ⟨δ,nonneg,t,drop1⟩ := h.2 x y ax ay bx by' plus same'.symm
  have drop := nonincrease b.task.g (y:=y) pos nn
  refine ⟨δ,nonneg,t,?_⟩
  exact Std.le_trans le (Std.le_trans drop drop1)

theorem softTrace {pool : List V} {xs : List (Snapshot V K P F)}
    (axis : ∀ a ∈ xs, a.task.xs.Nodup ∧ a.task.xs ⊆ pool) (steps : Chain Span xs) :
    Trace pool 2 (xs.map Snapshot.task) := by
  refine ⟨xs.map entry,by simp [List.map_map,Function.comp_def,entry],?_,?_⟩
  · intro e me
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp me
    exact ⟨(axis a ma).1,(axis a ma).2,fun x _ _ => by simp only [entry]; split <;> decide⟩
  · apply List.pairwise_map.mpr
    exact (pairwise (fun _ _ h => h) softMore steps).imp (fun h => related h)

theorem softBound {pool : List V} {xs : List (Snapshot V K P F)}
    (axis : ∀ a ∈ xs, a.task.xs.Nodup ∧ a.task.xs ⊆ pool) (steps : Chain Span xs) :
    total (xs.map Snapshot.task) ≤ 2 * pool.length * pool.length + xs.length := by
  simpa only [List.length_map] using FiveScanCost.bound (softTrace axis steps)

#print axioms softMore
#print axioms softTrace
#print axioms softBound
end FiveScanOuter
