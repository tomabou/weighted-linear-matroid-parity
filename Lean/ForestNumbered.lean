import ForestDepthRead

namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ForestLine.Executable ParitySenderTrack ParityExplore ParityUnits

namespace Executable.Ticket
variable {F P : Type} [IntModule P] [DecidableEq P]
  (e : Ticket F P) (u : Input F P)

def countDepth :=
  let c := select u e.z
  stepsToRoot (c.blockAt u) (c.prev u e.t e.b.state) e.b.state.R.length

def loadBook := e.book u (e.countDepth u)

variable [LE P]
def afterBook := (e.loadBook u).fold (e.branches u) (tip u + 2) (bud u + 2)

end Executable.Ticket

namespace Executive.Packet
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} (k : Packet u sc) {x r : Nat}

theorem counting (m : k.p.g.role x = .plus) (e : k.p.units.prev (k.p.g.block x) = some r) :
    k.raw.countDepth u (k.p.g.block r) < k.raw.countDepth u (k.p.g.block x) :=
  countedPrior (u:=k.p.units) (R:=k.raw.b.state.R) (fun i => (k.landed.send i).mp) m e

theorem countedRank : k.q.Ranked (select u k.raw.z) k.raw.b.state (k.raw.countDepth u) := by
  have ch := k.col.chronicle
  constructor
  · intro i p
    obtain ⟨x,live⟩ : ∃ x, k.q.node.live x := by
      rcases k.q.ends with ⟨m,_⟩|⟨m,_⟩|⟨m,_⟩ <;> exact ⟨_,m⟩
    have on := (k.nodeName _).mp live
    have eq : k.p.g.block x = slot u := on.2
    have parent : k.p.units.prev (k.p.g.block x) = some i := by
      rw [eq]
      exact parentAt.trans p
    have r := k.counting on.1 parent
    rw [eq] at r
    exact ⟨(k.ranked.center _ p).1,r⟩
  intro x sx ex ns
  obtain ⟨i,p,a⟩ := ch.ordinary k.ranked x sx ex ns
  have m := (ch.market.pattern.axes _ sx).1
  have eq : k.p.g.block x = x/2 := Post.outsideBlock k.read m ex
  have r := k.counting ((k.landed.send x).mpr sx) (r:=i) (by rw [eq]; exact p)
  rw [eq] at r
  exact ⟨i,a,r⟩

def numbered : Packet u sc := { k with D := k.raw.countDepth u, ranked := k.countedRank }

theorem loadedBook : (k.raw.loadBook u).Catalogue sc := k.numbered.catalogue

theorem completeBook (same : k.raw.together u = true) :
    (k.raw.afterBook u).Catalogue sc ∧ (k.raw.afterBook u).Calm (k.raw.again u).M := by
  let m := k.numbered
  obtain ⟨st,ed,_⟩ := ParitySenderScan.found m.p.atlas m.p.dual (dis m.valid) m.ordered
  rw [k.againRead]
  exact Book.physically m.directoryCovered m.catalogue m.valid (m.fork same) st.1 ed m.freeNames

#print axioms counting
#print axioms countedRank
#print axioms loadedBook
#print axioms completeBook

end Executive.Packet
end ForestLine
