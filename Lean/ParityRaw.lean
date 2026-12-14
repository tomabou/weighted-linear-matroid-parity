import ParityGrowthSolve
import ParityBare
import ParityGrowthWide

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-! Read only the arrays of the computed forest. No price decoding,
proof search, or iteration bound on the parent chains is supplied. -/
namespace ParityRaw
open Lean.Grind ParityCode ParityGrowthSolve ParityGrowthWide ParitySenderTrack
  ParitySenderPair ParityExplore ParityGrowth
variable {F P Q : Type} (u : Input F P) (s : State)

def rise : Nat → Nat → List Nat → Nat × List Nat
  | 0, x, a => (x,a)
  | k+1, x, a =>
    match s.parent (block u x) with
    | none => (x,a)
    | some y => rise k y (x::a)

def trace (x : Nat) := rise u s (s.depth (block u x)+1) x []
def base (x : Nat) := block u (trace u s x).1
def arm (x : Nat) :=
  let w := trace u s x
  w.1 :: w.2.flatMap (fun y => [s.gate (y/2),y])

variable (z : Result P)
def common := base u z.forest z.x = base u z.forest z.y
def route := arm u z.forest z.x ++ arm u z.forest z.y
def basis (t : ParityInit.Table Nat F) := ParityBare.swap t.B t.N (route u z)

variable [Field F] [IntModule Q] [LE Q] [LT Q] (p : Panel F Q)
structure Arrays (u : Input F P) (s : State) (p : Panel F Q) : Prop where
  groups : p.g.block = block u
  prior : p.units.prev = s.parent
  depth : p.units.depth = s.depth
  enter : ∀ i, p.atlas.I i = [s.gate (i/2)]
  exit : ∀ i, p.atlas.J i = [i]

variable {p u s z}
theorem climbs (a : Arrays u s p) (k i : Nat) (xs : List Nat) :
    climb p.units k i xs = rise u s k i xs := by
  induction k generalizing i xs with
  | zero => rfl
  | succ k ih =>
    rw [climb,rise,a.prior,a.groups]
    cases s.parent (block u i)
    · rfl
    · exact ih _ _

theorem rooted (a : Arrays u s p) (x : Nat) : root p.units x = base u s x := by
  rw [root,track,climbs a,a.depth,a.groups]
  rfl

theorem arm_eq (a : Arrays u s p) (x : Nat) : ParitySenderTrack.run p.atlas x = arm u s x := by
  simp only [ParitySenderTrack.run,track,climbs a,a.depth,a.groups,ParitySenderTrack.arm,
    tail,a.exit,a.enter,arm,trace,List.singleton_append]

theorem exact_route (a : Arrays u z.forest p) : path p.atlas z.x z.y = route u z := by
  rw [path,arm_eq a,arm_eq a]; rfl

#print axioms climbs
#print axioms rooted
#print axioms arm_eq
#print axioms exact_route
end ParityRaw
