import ForestAxes

/-!
Lift a second-collision packet to any allocation of off-axis gate
coordinates that preserves memberships on active axes and gives each
cut a common block. This also allows nested old source cuts inside the
new block: the block need not be equal to the cut index.
-/
namespace ForestLine.Executive
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityBud ParityGuard ParityExplore ParityBridge ParityLayout
  ParitySenderTrack ParitySenderPair ParitySenderCuts
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P}

structure Extended (k : Packet u sc) (s : Nat → Nat → Bool) (b : Nat → Nat) : Prop where
  agree : RouteDual.Agree k.p s
  old : ∀ i ∈ ParityExplore.axis k.p, b i = k.p.g.block i
  conf : ∀ l ∈ k.p.dual.cs, ∀ i j, s l i = true → s l j = true → b i = b j

namespace Extended
variable {k : Packet u sc} {s : Nat → Nat → Bool} {b : Nat → Nat}
  (a : Extended k s b) {i j : Nat}

noncomputable def g (_ : Extended k s b) := { k.p.g with block := b }

theorem block (hi : i ∈ ParityExplore.axis k.p) : a.g.block i = k.p.g.block i := a.old _ hi

theorem outside (e : k.p.graph.edge i j) (ne : a.g.block i ≠ a.g.block j) :
    k.p.g.block i ≠ k.p.g.block j := by
  obtain ⟨mi,mj⟩ := RouteDual.endpoints (p:=k.p) ((k.p.dual.edge i j).mp e).1
  rwa [a.block mi,a.block mj] at ne

noncomputable def units : ParityUnits.Units a.g Nat where
  ls := k.p.units.ls
  owner := k.p.units.owner
  depth := k.p.units.depth
  value := k.p.units.value
  prev := k.p.units.prev
  unit := k.p.units.unit
  privateLine := k.p.units.privateLine
  origin := k.p.units.origin
  parent := by
    intro i j si e
    rw [a.block (k.onChart si)] at e
    obtain ⟨sj,dep⟩ := k.p.units.parent i j si e
    rw [a.block (k.onChart si),a.block (k.onChart sj)]
    exact ⟨sj,dep⟩
  ready := by
    intro i si
    rw [a.block (k.onChart si)]
    exact k.p.units.ready i si

noncomputable def atlas : Atlas a.units (RouteDual.graph k.p s) where
  J := k.p.atlas.J
  I := k.p.atlas.I
  gate := k.p.atlas.gate
  rev := k.p.atlas.rev
  shift := k.p.atlas.shift
  tight := by
    intro i j st e
    exact k.p.atlas.tight i j ⟨a.outside e st.1,st.2⟩ e
  output := by
    intro v sv
    obtain ⟨own,h⟩ := k.p.atlas.output v sv
    refine ⟨own,?_⟩
    intro i mi
    obtain ⟨eq,z⟩ := h i mi
    refine ⟨?_,fun _ ne e => z _ (a.outside e ne) e⟩
    rw [a.block (k.out sv mi),a.block (k.onChart sv),eq]
  input := by
    intro v r sv e
    rw [a.block (k.onChart sv)] at e
    obtain ⟨own,ed,h⟩ := k.p.atlas.input v r sv e
    refine ⟨own,ed,?_⟩
    intro j mj
    obtain ⟨eq,free,z⟩ := h j mj
    rw [a.block (k.onChart sv)]
    refine ⟨(a.block (k.ins sv e mj)).trans eq,free,?_⟩
    intro i si ne f p hp
    exact z i si (a.outside f ne) f p hp
  listed := by
    intro v r sv e
    rw [a.block (k.onChart sv)] at e ⊢
    exact k.p.atlas.listed v r sv e

theorem real : ParitySenderReal.Real a.atlas k.p.B (ParityCollision.lines u) := by
  have h := k.valid.real
  refine ⟨h.nd,?_,?_,?_⟩
  · intro e he
    obtain ⟨l,r⟩ := k.realPair he
    rw [a.block l,a.block r]
    exact h.owner e he
  · intro v sv e
    rw [a.block (k.onChart sv)] at e
    exact h.rootLine v sv e
  intro i j si e
  rw [a.block (k.onChart si)] at e
  exact h.full i j si e

theorem locality : Local a.atlas := by
  have loc := k.valid.loc
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨l,m,_,rfl⟩ i j h g
    exact a.conf l m i j h g
  · intro i si
    exact RouteLocal.port a.agree (k.out si) (k.out si)
      (k.p.atlas.output i si).1 (loc.out i si)
  intro i j si e
  rw [a.block (k.onChart si)] at e
  have small : k.p.atlas.I i ++ k.p.atlas.J i ⊆ ParityExplore.axis k.p := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun hi => k.ins si e hi) (fun hi => k.out si hi)
  obtain ⟨port,one⟩ := loc.ins i j si e
  exact ⟨RouteLocal.port a.agree small (k.ins si e) (k.p.atlas.input i j si e).1 port,
    RouteLocal.one a.agree small one⟩

theorem marks : Marks a.atlas := by
  have m := k.valid.marks
  constructor
  · intro t ht i si
    exact RouteLocal.mark a.agree (k.out si) (fun _ h => m.left _ h i si) t ht
  intro t ht i j si e
  rw [a.block (k.onChart si)] at e
  exact RouteLocal.mark a.agree (k.ins si e) (fun _ h => m.right _ h i j si e) t ht

#print axioms block
#print axioms outside
#print axioms real
#print axioms locality
#print axioms marks

end Extended
end ForestLine.Executive
