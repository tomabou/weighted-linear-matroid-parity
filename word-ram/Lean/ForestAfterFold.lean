import ForestMeasured
import ForestDevice

/-!
The remaining interface at the next fold is representation of the
computed arrays and post-merge invariants (not a black-box progress
claim). In particular the work drop, missed collision and unchanged
basis are conclusions, not hypotheses.
-/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ForestLine.Executable ParityExplore ParityGuard ParitySenderTrack
  ParityBud ParityCollision ParityFrontier ParityFrontierRound
variable {F P T : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P}

namespace Executable
structure MatchesFold (u : Input F P) (e : Ticket F P) (p : Panel F (Lex P)) : Prop where
  board : Shelf.fromPanel p = e.again u
  send : ∀ i, p.g.role i = .plus ↔ i ∈ e.extended u
  real : ∀ i ∈ ends (lines u), p.g.block i = e.regroup u i
  blocks : ∀ i ∈ e.extended u, p.g.block i = e.regroup u i
  heights : ∀ i ∈ e.extended u, p.g.h i = e.b.state.h i

omit [DecidableEq F] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P]
    [OrderedAdd P] [DecidableLE P] [IntModule P] [LE P] in
theorem externalEq {Q : Type} [IntModule Q] [LE Q] [LT Q]
    [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]
    {p : Panel F Q} (v : Valid u p) {i j : Nat}
    (d : Outside p.g i j) (a : p.graph.edge i j) :
    Touch p.M i j ∧ p.g.h i + p.g.h j = 0 := by
  obtain ⟨edge,eq⟩ := (p.dual.edge _ _).mp a
  refine ⟨edge.imp (fun m => m.2.2) (fun m => m.2.2),?_⟩
  rw [ParityProgressNext.separate (fun k hk h => Bool.eq_false_iff.mpr
    (fun e => d (v.confined k hk i j h e)))] at eq
  rw [v.initial]
  unfold ParityProgressWitness.height
  grind

#print axioms externalEq

end Executable

namespace Executive.Packet
variable (k : Packet u sc) {p : Panel F (Lex P)}

theorem missedAgain (same : k.raw.together u = true) (v : Valid u p)
    (a : MatchesFold u k.raw p) : meet p = none := by
  apply (ParitySenderScan.missed p.atlas p.dual (dis v) v.live).mpr
  intro i j strong edge
  obtain ⟨nz,eq⟩ := externalEq v strong.1 edge
  have mi := (a.send _).mp strong.2.1
  have mj := (a.send _).mp strong.2.2
  rw [a.heights i mi,a.heights j mj] at eq
  have apart : k.raw.regroup u i ≠ k.raw.regroup u j := by
    rw [←a.blocks i mi,←a.blocks j mj]
    exact strong.1
  apply k.noStrong same mi mj apart eq
  rw [←a.board]
  exact nz

theorem folded (same : k.raw.together u = true) (v : Valid u p)
    (a : MatchesFold u k.raw p) :
    p.B = k.p.B ∧ Fold (ends (lines u)) k.p p ∧
      budget p (ends (lines u)) < budget k.p (ends (lines u)) := by
  have eq := congrArg Shelf.B a.board
  refine ⟨eq.trans k.rebuilt.2.2.1,?_⟩
  have m : Regroup (ends (lines u)) k.p p (k.raw.branches u) := by
    refine ⟨a.real,?_⟩
    intro i hi
    have n := k.raw.retained u ((k.landed.send _).mp hi)
    exact ⟨i,(a.send i).mpr n,a.blocks _ n⟩
  exact k.progress same v m (fun _ => k.missedAgain same v a)

#print axioms missedAgain
#print axioms folded

end Executive.Packet

namespace Executive.Device

def Realize (d : Device F P T) (u : Input F P) (sc : Scalars P) (J : T → Prop) :=
  ∀ k : Packet u sc, k.raw.together u = true →
    let t := d.fold k.raw
    J t ∧ MatchesFold u k.raw (d.view t)

theorem folded {d : Device F P T} {J : T → Prop}
    (valid : ∀ t, J t → Valid u (d.view t)) (m : d.Realize u sc J) :
    d.FoldRule u sc J := by
  intro k same
  obtain ⟨j,h⟩ := m k same
  have f := k.folded same (valid _ j) h
  exact ⟨j,f.1,f.2.1⟩

#print axioms folded

end Executive.Device
end ForestLine
