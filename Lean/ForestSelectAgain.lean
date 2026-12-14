import ForestDecision
import ForestFuse

/-!
Read the actual *next* common-block fork from the two raw climbs,
with no uniqueness-of-outlet requirement and no ranking oracle.
Its key list is nonempty and duplicate-free. If the parent/outlet
test fails, every regrouping realizing these keys strictly reduces
the number of real frontier classes.
-/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowthSolve ParityGrowthFork
  ForestLine.Executable ParityExplore ParitySenderTrack ParityBud
  ParityFrontier ParityFrontierRound ParityCollision ParityGrowth
variable {F P : Type} {u : Input F P}

namespace Executable.Ticket
variable [IntModule P] [DecidableEq P] (e : Ticket F P) (u : Input F P)

def splitAt (x y : Nat) :=
  let c := select u e.z
  let a := c.traceAt u e.t e.b.state x
  let b := c.traceAt u e.t e.b.state y
  trim (c.blockAt u) a.1 b.1 a.2 b.2

def branches := e.splitAt u e.orientation.1 e.orientation.2
def groups := (e.branches u).keys ((select u e.z).blockAt u)
def regroup := (e.branches u).fuse ((select u e.z).blockAt u)
def immediate := decide ((e.groups u).length = 1)
end Executable.Ticket

namespace Executive.Packet
variable [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} (k : Packet u sc) {x y : Nat}

theorem landedBlocks : LandedBlocks (ends (lines u)) k.p := by
  intro i si
  have mem := (k.col.chronicle.market.pattern.axes _ ((k.landed.send _).mp si)).1
  exact ⟨i,(live_iff u i).mpr mem,rfl⟩

theorem splitAt (hit : meet k.p = some (x,y))
    (same : root k.p.units x = root k.p.units y) :
    Fork k.p.units x y (k.raw.splitAt u x y) := by
  obtain ⟨ne,sx,sy⟩ := (ParitySenderScan.found k.p.atlas k.p.dual (dis k.valid) hit).1
  have wx := (generated k.p.units sx).2
  have wy := (generated k.p.units sy).2
  have result := trimFork wx wy same ne
  have ix := (k.landed.send _).mp sx
  have iy := (k.landed.send _).mp sy
  have tx : track k.p.units x = (select u k.raw.z).traceAt u k.raw.t k.raw.b.state x :=
    trackExact (Post.indexed k.read k.col.chronicle k.ranked) rfl ix
  have ty : track k.p.units y = (select u k.raw.z).traceAt u k.raw.t k.raw.b.state y :=
    trackExact (Post.indexed k.read k.col.chronicle k.ranked) rfl iy
  rw [tx,ty] at result
  exact result

theorem fork (same : k.raw.together u = true) :
    Fork k.p.units k.raw.orientation.1 k.raw.orientation.2 (k.raw.branches u) :=
  k.splitAt k.ordered (k.rootsAgree.mp same)

theorem grouped (same : k.raw.together u = true) :
    (k.raw.groups u).Nodup ∧ 0 < (k.raw.groups u).length ∧
    ∀ i ∈ k.raw.groups u, ∃ a ∈ ends (lines u), k.p.g.block a = i :=
  ⟨(k.fork same).keys,(k.fork same).positive,fun _ m => (k.fork same).witness k.landedBlocks m⟩

theorem progress (same : k.raw.together u = true)
    {p : Panel F (Lex P)} (v : Valid u p)
    (move : Regroup (ends (lines u)) k.p p (k.raw.branches u))
    (singleton : k.raw.immediate u = true → meet p = none) :
    Fold (ends (lines u)) k.p p ∧
    budget p (ends (lines u)) < budget k.p (ends (lines u)) := by
  have h := k.fork same
  have step := h.fold k.landedBlocks move v
    (fun e => singleton (decide_eq_true (h.adjacent.mp e)))
  exact ⟨step,ParityFrontierRound.merge (ParityPad.nd u) k.ordered step⟩

#print axioms landedBlocks
#print axioms splitAt
#print axioms fork
#print axioms grouped
#print axioms progress

end Executive.Packet
end ForestLine
