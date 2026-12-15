import ForestSlots

/-! Read the post-augmentation basis and route directly from the
finite ticket, with no dependence on a proof-bearing forest or rank
oracle. The first-collision primal arrays are unchanged by the
resumed search up to the swap at a distinct-root second collision. -/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityBud ParityGuard ForestLine.Executable ParityExplore ParityBridge ParityLayout
  ParityPriceMotion ParityConnectGate ParityPeelPass ParitySenderTrack ParitySenderPair
variable {F P : Type} {u : Input F P} [IntModule P] [DecidableEq P]

namespace Executable.Ticket
variable (e : Ticket F P) (u : Input F P) (i j : Nat)

def itinerary := (select u e.z).routeAt u e.t e.b.state i j
def augmented := ParityBare.swap e.t.B e.t.N (e.itinerary u i j)
def remainder := ParityBare.swap e.t.N e.t.B (e.itinerary u i j)
def ancestor (e : Ticket F P) (u : Input F P) (i : Nat) :=
  (select u e.z).rootAt u e.t e.b.state i
end Executable.Ticket

namespace Executive.Packet
variable [LE P] [DecidableLE P] [Field F] [DecidableEq F]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} (a : Packet u sc) {i j : Nat} (f : meet a.p = some (i,j))

include f
theorem itineraryRead : path a.p.atlas i j = a.raw.itinerary u i j :=
  (a.edgeRead f).2.2.2

theorem basisRead :
    ParityBare.swap a.p.B a.p.N (path a.p.atlas i j) = a.raw.augmented u i j := by
  rw [a.itineraryRead f]; rfl

theorem remainderRead :
    ParityBare.swap a.p.N a.p.B (path a.p.atlas i j) = a.raw.remainder u i j := by
  rw [a.itineraryRead f]; rfl

theorem rootsRead : root a.p.units i = a.raw.ancestor u i ∧
    root a.p.units j = a.raw.ancestor u j :=
  ⟨(a.edgeRead f).2.1,(a.edgeRead f).2.2.1⟩

#print axioms itineraryRead
#print axioms basisRead
#print axioms remainderRead
#print axioms rootsRead
end Executive.Packet
end ForestLine
