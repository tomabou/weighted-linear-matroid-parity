import ForestDeskClip

/-!
# One no-price-change frontier

The exact work measure counts unreached axes and the current
collision bit. A discovery must consume an actual idle receiver;
a raw fold can introduce only non-idle dummies and always resets
the collision bit. The bound is local to a scan between motions.
-/
namespace ForestLine.Executable.Desk
open Lean.Grind ParityPrice ParityCode ParityGuard ParityUnits
variable {F P : Type} [Field F] [IntModule P] [LE P] [DecidableEq F] [DecidableEq P]
  {a b : Desk F P} {sc : Scalars P} {c : Cutout} {i j t d x y : Nat}

def quota (a : Desk F P) :=
  2 * (a.domain .idle).length + if a.meet.isSome then 1 else 0

omit [LE P] in
theorem limit (a : Desk F P) : a.quota ≤ 2*a.shelf.axes.length+1 := by
  have m : (a.domain .idle).length ≤ a.shelf.axes.length := List.length_filter_le _ _
  unfold quota; split <;> omega

omit [DecidableEq F] [DecidableEq P] in
theorem idleSubset (fresh : a.shelf.Fresh (a.tag c t d)) :
    (a.clip c t d).domain .idle ⊆ a.domain .idle := by
  intro i h
  obtain ⟨m,e⟩ := List.mem_filter.mp h
  obtain ⟨old,idle,_⟩ := LiveState.idleOrigin fresh m (of_decide_eq_true e)
  exact List.mem_filter.mpr ⟨old,decide_eq_true idle⟩

namespace LiveState
variable (v : a.LiveState sc)
include v

theorem growDrop (w : b.LiveState sc) (discover : a.discover = some (i,j))
    (old : b.domain .idle ⊆ a.domain .idle) (on : b.s.g.role j ≠ .idle) :
    b.quota < a.quota := by
  obtain ⟨_,_,idle,_,edge⟩ := v.discovered discover
  have hit : j ∈ a.domain .idle :=
    List.mem_filter.mpr ⟨(Shelf.places v.sparse edge).2,decide_eq_true idle⟩
  have absent : j ∉ b.domain .idle := fun m =>
    on (of_decide_eq_true (List.mem_filter.mp m).2)
  have lt : (b.domain .idle).length < (a.domain .idle).length :=
    ParityFrontier.strict (w.sparse.1.filter _) old ⟨j,hit,absent⟩
  unfold quota
  split <;> split <;> omega

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Units a.s.g Nat}

theorem clipDrop (prev : u.prev = a.s.prev) (depth : u.depth = a.s.depth)
    (f : Fork u x y c) (h : a.meet = some (x,y)) (fresh : a.shelf.Fresh (a.tag c t d)) :
    (a.clip c t d).quota < a.quota := by
  obtain ⟨next,done⟩ := v.clipped prev depth f h fresh
  have le : ((a.clip c t d).domain .idle).length ≤ (a.domain .idle).length :=
    ParityForecast.distinct_cost (next.sparse.1.filter _) (fun _ m => idleSubset fresh m)
  rw [quota,quota,done,h]
  simp only [Option.isSome_none,Option.isSome_some,Bool.false_eq_true,↓reduceIte]
  omega

#print axioms growDrop
#print axioms clipDrop
end LiveState

#print axioms limit
#print axioms idleSubset
end ForestLine.Executable.Desk
