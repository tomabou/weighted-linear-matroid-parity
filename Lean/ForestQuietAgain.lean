import ForestOutlets

/-!
Strong-edge exclusion after a genuine second merge. This is not
limited to the adjacent case: the new roster includes the previously
negative internal gates. A gate with external opposite height would
point back to its own parent by injectivity. An old-old pair would
have to be the preceding collision by Sidon uniqueness.
-/
namespace ForestLine.Executive.Packet
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ForestLine.Executable ParityExplore ParityGuard ParitySenderTrack
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} (k : Packet u sc) {i j r : Nat}

theorem opened (same : k.raw.together u = true)
    (m : i ∈ k.raw.extended u) :
    i ∈ k.raw.b.state.R ∨
      (k.p.g.block i ∈ k.raw.groups u ∧
        ∃ r ∈ k.raw.b.state.R, k.p.g.block r ∈ k.raw.groups u ∧
          k.p.graph.edge r i ∧ k.raw.b.state.h r + k.raw.b.state.h i = 0) := by
  rcases List.mem_append.mp m with old|new
  · exact .inl old
  obtain ⟨l,ml,e⟩ := List.mem_filterMap.mp new
  obtain ⟨z,sz,eq⟩ := (k.fork same).points ml
  subst l
  let c := select u k.raw.z
  let s := k.raw.b.state
  change (match c.prev u k.raw.t s (c.blockAt u z) with
    | none => none
    | some r => if c.blockAt u r ∈ k.raw.groups u then
      some (Choice.gateAt u s (c.blockAt u z)) else none) = some i at e
  cases pr : c.prev u k.raw.t s (c.blockAt u z) with
  | none => rw [pr] at e; contradiction
  | some r =>
    simp only [pr] at e
    split at e
    next mr =>
      have hx := (k.landed.send _).mp sz
      have g : k.p.atlas.gate z = i :=
        (Post.gateChoice k.read k.col.chronicle (k.col.chronicle.ordinary k.ranked) hx pr).trans
          (Option.some.inj e)
      obtain ⟨sr,d⟩ := k.p.units.parent z r sz pr
      obtain ⟨mg,er,ig⟩ := k.p.atlas.input z r sz pr
      rw [g] at mg er
      have hi := (ig i mg).1
      have diff : k.p.g.block r ≠ k.p.g.block i := by
        rw [hi]
        exact fun eq => Nat.ne_of_lt d (congrArg k.p.units.depth eq)
      exact .inr ⟨hi.symm ▸ ml,r,(k.landed.send _).mp sr,mr,er,
        Post.oppositeHeights k.read k.col.chronicle.market diff er⟩
    contradiction

theorem within (mi : k.p.g.block i ∈ k.raw.groups u)
    (mj : k.p.g.block j ∈ k.raw.groups u) : k.raw.regroup u i = k.raw.regroup u j := by
  change (k.raw.branches u).fuse k.p.g.block i = (k.raw.branches u).fuse k.p.g.block j
  change k.p.g.block i ∈ (k.raw.branches u).keys k.p.g.block at mi
  change k.p.g.block j ∈ (k.raw.branches u).keys k.p.g.block at mj
  rw [Cutout.fuse,Cutout.fuse,ite_eq_left mi,ite_eq_left mj]

theorem preceding (same : k.raw.together u = true)
    (apart : k.raw.regroup u k.raw.orientation.1 ≠ k.raw.regroup u k.raw.orientation.2) :
    ¬Touch (k.raw.again u).M k.raw.orientation.1 k.raw.orientation.2 := by
  obtain ⟨d,l,r⟩ := (ParitySenderScan.found k.p.atlas k.p.dual (dis k.valid) k.ordered).1
  rcases (k.fork same).outlets d with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · exact False.elim (apart (k.within a b))
  · exact fun e => k.noParentContact same b (k.onChart l) a e.symm
  exact k.noParentContact same b (k.onChart r) a

theorem surviving (same : k.raw.together u = true)
    (hi : i ∈ k.raw.b.state.R) (hj : j ∈ k.raw.b.state.R)
    (apart : k.raw.regroup u i ≠ k.raw.regroup u j)
    (eq : k.raw.b.state.h i + k.raw.b.state.h j = 0) : ¬Touch (k.raw.again u).M i j := by
  obtain ⟨⟨d,l,r⟩,a,_⟩ := ParitySenderScan.found k.p.atlas k.p.dual (dis k.valid) k.ordered
  have diff : k.p.g.block i ≠ k.p.g.block j :=
    fun e => apart ((k.raw.branches u).respect e)
  have other := Post.oppositeHeights k.read k.col.chronicle.market d a
  have sid := k.col.chronicle.sidon hi hj ((k.landed.send _).mp l) ((k.landed.send _).mp r)
    (Post.separatedBlock k.read diff) (Post.separatedBlock k.read d)
    (congrArg Lex.aux (eq.trans other.symm))
  rcases sid with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact k.preceding same apart
  exact fun e => k.preceding same apart.symm e.symm

theorem gateQuiet (hi : i ∈ k.raw.b.state.R)
    (mj : k.p.g.block j ∈ k.raw.groups u) (hr : r ∈ k.raw.b.state.R)
    (mr : k.p.g.block r ∈ k.raw.groups u)
    (e : k.raw.b.state.h r + k.raw.b.state.h j = 0)
    (eq : k.raw.b.state.h i + k.raw.b.state.h j = 0) :
    k.raw.regroup u i = k.raw.regroup u j := by
  have t : k.raw.b.state.h i = k.raw.b.state.h r := by grind
  have ir := k.col.chronicle.senderDistinct hi hr (congrArg Lex.aux t)
  rw [ir]
  exact k.within mr mj

theorem noStrong (same : k.raw.together u = true)
    (hi : i ∈ k.raw.extended u) (hj : j ∈ k.raw.extended u)
    (apart : k.raw.regroup u i ≠ k.raw.regroup u j)
    (eq : k.raw.b.state.h i + k.raw.b.state.h j = 0) : ¬Touch (k.raw.again u).M i j := by
  rcases k.opened same hi with old|⟨mi,r,hr,mr,_,e⟩ <;>
    rcases k.opened same hj with old'|⟨mj,r',hr',mr',_,e'⟩
  · exact k.surviving same old old' apart eq
  · exact False.elim (apart (k.gateQuiet old mj hr' mr' e' eq))
  · exact False.elim (apart.symm (k.gateQuiet old' mi hr mr e
      (by rw [AddCommMonoid.add_comm]; exact eq)))
  exact False.elim (apart (k.within mi mj))

#print axioms opened
#print axioms within
#print axioms preceding
#print axioms surviving
#print axioms gateQuiet
#print axioms noStrong

end ForestLine.Executive.Packet
