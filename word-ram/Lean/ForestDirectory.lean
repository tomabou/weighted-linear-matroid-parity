import ForestMarkGate
import ForestSignRead

/-! Read the all-forward directory directly from the finite arrays
of a computed ticket. Depth is an arbitrary topological numbering:
the choice of a number cannot affect the set of eligible ports. -/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ForestChain ForestLine.Executable ParityRoute ParityPriceRead ParityExplore

namespace Executable.Ticket
variable {F P : Type} [IntModule P] [DecidableEq P]
  (e : Ticket F P) (u : Input F P) (D : Nat → Nat)

def book : Book P :=
  let c := select u e.z
  let s := e.b.state
  let b : Book P := ⟨c.chart u e.t s,ids u,coeff e.t.B,c.owner u,c.prev u e.t s,
    D,Choice.gateAt u s,fun _ => false,-(s.time + e.z.time)⟩
  { b with candidate := b.enroll s.R }

end Executable.Ticket

namespace Executive.Packet
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} (k : Packet u sc) {x r i : Nat}

abbrev directory := k.raw.book u k.D

theorem gateIndex (sx : k.p.g.role x = .plus)
    (e : k.p.units.prev (k.p.g.block x) = some r) :
    k.p.atlas.gate x = k.directory.gate (k.p.g.block x) :=
  Post.gateChoice k.read k.col.chronicle (k.col.chronicle.ordinary k.ranked)
    ((k.landed.send _).mp sx) e

theorem eligible : k.directory.Enrollment k.raw.b.state.R := by
  refine ⟨fun i => (k.landed.send i).symm,fun _ => rfl,?_⟩
  intro x r sx e
  obtain ⟨m,_,p⟩ := k.p.atlas.input x r sx e
  exact ((k.gateIndex sx e).symm ▸ (p _ m).1 :
    k.p.g.block (k.directory.gate (k.p.g.block x)) = k.p.g.block x)

theorem directoryCovered : k.directory.Covered k.p := by
  intro i e
  rcases (k.eligible.named i).mp e with m|⟨x,sx,p,rfl⟩
  · exact k.onChart m
  obtain ⟨r,pr⟩ := Option.ne_none_iff_exists'.mp p
  have hit := ((k.p.dual.edge _ _).mp (k.p.atlas.input _ _ sx pr).2.1).1
  change k.directory.gate (k.p.g.block x) ∈ _
  rw [←k.gateIndex sx pr]
  rcases hit with m|m
  · exact List.mem_append_right _ m.2.1
  exact List.mem_append_left _ m.1

theorem gateSilent (sx : k.p.g.role x = .plus)
    (e : k.p.units.prev (k.p.g.block x) = some r) :
    k.p.g.role (k.p.atlas.gate x) ≠ .plus := by
  have ch := k.col.chronicle
  have v := (k.landed.send x).mp sx
  change k.p.g.role ((select u k.raw.z).receiver u x) ≠ .plus
  intro a
  have bad := (k.landed.send _).mp a
  by_cases inc : k.q.lines (x/2)
  · rw [(Post.consumedAt k.read inc).2] at bad
    exact (fresh (ch.market.pattern.axes _ bad).1).2 rfl
  rw [(Post.unconsumedAt k.read inc).2] at bad
  have ns := Bool.eq_false_iff.mpr (fun src =>
    Option.some_ne_none _ (e.symm.trans ((ch.rooted k.read k.ranked v inc).mpr src)))
  obtain ⟨_,_,anc⟩ := ch.ordinary k.ranked _ v inc ns
  exact anc.hidden bad

theorem indexParent (sx : k.directory.g.role x = .plus)
    (e : k.directory.prev (k.directory.g.block x) = some r) :
    k.directory.g.role r = .plus ∧
    k.directory.depth (k.directory.g.block r) < k.directory.depth (k.directory.g.block x) ∧
    k.directory.g.role (k.directory.gate (k.directory.g.block x)) ≠ .plus ∧
    k.directory.g.h r + k.directory.g.h (k.directory.gate (k.directory.g.block x)) = 0 := by
  obtain ⟨sr,prior⟩ := k.p.units.parent x r sx e
  obtain ⟨m,ed,z⟩ := k.p.atlas.input x r sx e
  have ne : k.p.g.block r ≠ k.p.g.block (k.p.atlas.gate x) := by
    rw [(z _ m).1]
    exact fun a => Nat.lt_irrefl _ (a ▸ prior)
  refine ⟨sr,prior,?_,?_⟩
  · change k.p.g.role (k.directory.gate (k.p.g.block x)) ≠ .plus
    rw [←k.gateIndex sx e]
    exact k.gateSilent sx e
  change k.p.g.h r + k.p.g.h (k.directory.gate (k.p.g.block x)) = 0
  rw [←k.gateIndex sx e]
  exact (externalEq k.valid ne ed).2

#print axioms gateIndex
#print axioms eligible
#print axioms directoryCovered
#print axioms gateSilent
#print axioms indexParent

end Executive.Packet
end ForestLine
