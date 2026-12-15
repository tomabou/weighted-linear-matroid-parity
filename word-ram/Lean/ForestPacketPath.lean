import ForestAxes
import RoutePlan

/-! The prior dummy pair stays together on the computed second path.
For a normal block its tip occurs precisely when the path meets the
positive cut, so the stay/retire decision is available before layout. -/
namespace ForestLine.Executive.Packet
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityBud ParityGuard ForestLine.Executable ParityExplore ParityBridge ParityLayout
  ParitySenderTrack ParitySenderPair
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} (k : Packet u sc) {i j x y : Nat} {xs ys : List Nat}

def Shape (L : List Nat) : Prop :=
  (tip u ∈ L ↔ bud u ∈ L) ∧
  (k.q.parent ≠ none → ∀ i ∈ L, k.q.interior i → tip u ∈ L)

theorem joined (a : k.Shape xs) (b : k.Shape ys) : k.Shape (xs++ys) := by
  refine ⟨by simp only [List.mem_append,a.1,b.1],?_⟩
  intro np i hi ci
  exact List.mem_append.mpr ((List.mem_append.mp hi).imp
    (fun m => a.2 np i m ci) (fun m => b.2 np i m ci))

theorem exteriorShape (ex : ∀ i∈xs, i/2∈ids u ∧ ¬k.q.lines (i/2)) : k.Shape xs := by
  refine ⟨iff_of_false (fun m => (fresh (ex _ m).1).1 rfl) (fun m => (fresh (ex _ m).1).2 rfl),?_⟩
  intro _ i mi ci
  exact ((ex i mi).2 ((k.q.interiorReal (ex i mi).1).mp ci)).elim

theorem rootShape (sx : k.p.g.role x = .plus) (pr : k.p.units.prev (k.p.g.block x) = none) :
    k.Shape (k.p.atlas.J x) := by
  let c := select u k.raw.z
  change c.prev u k.raw.t k.raw.b.state (c.blockAt u x) = none at pr
  change k.Shape (c.outlet u x)
  by_cases inc : k.q.lines (x/2)
  · rw [Post.insideBlock k.read inc,parentAt,k.read.parent] at pr
    have np := Option.map_eq_none_iff.mp pr
    rw [(Post.consumedAt k.read inc).1]
    have m := ForestFirstPorts.exactChoice k.cert.pending.1 k.read.chosen inc
    refine ⟨iff_of_false ?_ ?_, fun h => (h np).elim⟩
    · intro ht
      have a := (m.within ht).resolve_right (fun e => e.1 np)
      exact (fresh (k.q.reached _ a).1).1 rfl
    exact fun hb => k.q.budOff (.inl (m.within hb))
  rw [(Post.unconsumedAt k.read inc).1]
  apply k.exteriorShape
  intro i hi
  obtain rfl := List.mem_singleton.mp hi
  exact ⟨(k.col.chronicle.market.pattern.axes _ ((k.landed.send _).mp sx)).1,inc⟩

theorem childShape (sx : k.p.g.role x = .plus)
    (pr : k.p.units.prev (k.p.g.block x) = some y) :
    k.Shape (k.p.atlas.I x ++ k.p.atlas.J x) := by
  let c := select u k.raw.z
  change c.prev u k.raw.t k.raw.b.state (c.blockAt u x) = some y at pr
  change k.Shape ([c.receiver u x] ++ c.outlet u x)
  by_cases inc : k.q.lines (x/2)
  · rw [Post.insideBlock k.read inc,parentAt,k.read.parent] at pr
    have np : k.q.parent ≠ none := fun e => by rw [e] at pr; contradiction
    have z := ForestFirstPorts.exactChoice k.cert.pending.1 k.read.chosen inc
    have root := (z.origin.resolve_left (fun e => np e.1)).2
    rw [(Post.consumedAt k.read inc).1,(Post.consumedAt k.read inc).2,
      ForestFirstPorts.choiceRoute,root]
    exact ⟨iff_of_true (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self,
      fun _ _ _ _ => List.mem_cons_of_mem _ List.mem_cons_self⟩
  rw [(Post.unconsumedAt k.read inc).1,(Post.unconsumedAt k.read inc).2]
  have old := (k.col.chronicle.market.pattern.axes _ ((k.landed.send _).mp sx)).1
  apply k.exteriorShape
  intro i hi
  simp only [List.singleton_append,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl
  · rw [(partner x).1]
    exact ⟨old,inc⟩
  exact ⟨old,inc⟩

theorem tailShape (h : Way k.p.units x xs y) : k.Shape (tail k.p.atlas xs) := by
  induction h with
  | last => exact k.exteriorShape (by simp [tail])
  | @next i j js y sj e _ ih =>
    rw [tail_step,arm,←List.append_assoc]
    exact k.joined (k.childShape sj e) ih

theorem runShape (sx : k.p.g.role x = .plus) :
    k.Shape (ParitySenderTrack.run k.p.atlas x) := by
  obtain ⟨pr,w⟩ := generated k.p.units sx
  exact k.joined (k.rootShape (ParitySenderTrack.start w) pr) (k.tailShape w)

theorem pathShape (f : meet k.p = some (i,j)) : k.Shape (path k.p.atlas i j) :=
  let a := (ParitySenderScan.found _ _ (dis k.valid) f).1
  k.joined (k.runShape a.2.1) (k.runShape a.2.2)

variable (f : meet k.p = some (i,j)) (diff : root k.p.units i ≠ root k.p.units j)
include f diff

theorem span : ∀ l∈path k.p.atlas i j, l/2∈ids u ∨
    (k.q.parent ≠ none ∧ (l=tip u ∨ l=bud u)) :=
  fun l m => (k.axes l).mp (RoutePlan.onAxis k.valid f diff m)

omit diff
theorem paired : tip u ∈ path k.p.atlas i j ↔ bud u ∈ path k.p.atlas i j :=
  (k.pathShape f).1

theorem touched (np : k.q.parent ≠ none) :
    pop (k.q.area (slot u)) (path k.p.atlas i j) ≠ 0 ↔ tip u ∈ path k.p.atlas i j := by
  constructor
  · intro pay
    apply Classical.byContradiction
    intro no
    exact pay ((ParityTight.zero _).mpr (fun l m a =>
      no ((k.pathShape f).2 np l m (k.q.inSlot.mp a))))
  exact fun mt zero => (ParityTight.zero _).mp zero _ mt (k.q.inSlot.mpr (.inr ⟨np,rfl⟩))

#print axioms joined
#print axioms exteriorShape
#print axioms rootShape
#print axioms childShape
#print axioms tailShape
#print axioms runShape
#print axioms pathShape
#print axioms span
#print axioms paired
#print axioms touched

end ForestLine.Executive.Packet
