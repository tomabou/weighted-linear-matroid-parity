import ForestPacket
import RouteLocal

/-! Axis support of senders, outlets and inlets on the current panel.
Coordinates to be allocated off axis cannot affect any of these lists. -/
namespace ForestLine.Executive.Packet
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityBud ParityGuard ForestLine.Executable ParityExplore ParityBridge ParityLayout
  ParitySenderTrack ParitySenderPair
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} (k : Packet u sc) {i j : Nat}

theorem axes (i : Nat) : i ∈ ParityExplore.axis k.p ↔
    i/2 ∈ ids u ∨ (k.q.parent ≠ none ∧ (i = tip u ∨ i = bud u)) := by
  change i ∈ (k.raw.t.B ++ dr (k.q.ds.map k.q.pairAt)) ++
    (k.raw.t.N ++ dc (k.q.ds.map k.q.pairAt)) ↔ _
  rw [(grouping _ _ _ _).mem_iff,List.mem_append,
    ←k.cert.pending.1.part.mem_iff,live_iff,(split_dummy _).mem_iff]
  cases pr : k.q.parent with
  | none => simp [k.q.noSlots pr,ends]
  | some r =>
    rw [k.q.slotsOf pr,Post.pack]
    split <;> simp [ends,or_comm]

theorem realAxis (m : i/2 ∈ ids u) : i ∈ ParityExplore.axis k.p :=
  (k.axes i).mpr (.inl m)

theorem interiorAxis (m : k.q.interior i) : i ∈ ParityExplore.axis k.p :=
  (k.axes i).mpr (m.imp (fun h => (k.q.reached _ h).1) (fun h => ⟨h.1,.inl h.2⟩))

theorem onChart (si : k.p.g.role i = .plus) : i ∈ ParityExplore.axis k.p :=
  k.realAxis (k.col.chronicle.market.pattern.axes _ ((k.landed.send _).mp si)).1

theorem realPair {e : Nat × Nat} (he : e ∈ ParityCollision.lines u) :
    e.1 ∈ ParityExplore.axis k.p ∧ e.2 ∈ ParityExplore.axis k.p :=
  ⟨k.realAxis ((live_iff _ _).mp (ParityTight.ends_iff.mpr ⟨e,he,.inl rfl⟩)),
    k.realAxis ((live_iff _ _).mp (ParityTight.ends_iff.mpr ⟨e,he,.inr rfl⟩))⟩

theorem out (si : k.p.g.role i = .plus) : k.p.atlas.J i ⊆ ParityExplore.axis k.p := by
  change (select u k.raw.z).outlet u i ⊆ _
  by_cases inc : k.q.lines (i/2)
  · rw [(Post.consumedAt k.read inc).1]
    have m := ForestFirstPorts.exactChoice k.cert.pending.1 k.read.chosen inc
    exact fun _ hi => k.interiorAxis (m.within hi)
  rw [(Post.unconsumedAt k.read inc).1]
  exact fun _ m => (List.mem_singleton.mp m).symm ▸ k.onChart si

theorem ins (si : k.p.g.role i = .plus) (e : k.p.units.prev (k.p.g.block i) = some j) :
    k.p.atlas.I i ⊆ ParityExplore.axis k.p := by
  have edge := (k.p.atlas.input i j si e).2.1
  have mem := (RouteDual.endpoints (p:=k.p) ((k.p.dual.edge _ _).mp edge).1).2
  change [k.p.atlas.gate i] ⊆ _
  exact fun _ m => (List.mem_singleton.mp m).symm ▸ mem

#print axioms axes
#print axioms realAxis
#print axioms interiorAxis
#print axioms onChart
#print axioms realPair
#print axioms out
#print axioms ins

end ForestLine.Executive.Packet
