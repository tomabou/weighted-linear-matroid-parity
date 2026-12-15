import ParityConnectJoint
import ParityUnperturb
import ParitySenderScan

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-! Interface at the end of a search. Everything including AP1, AP3,
the matrix support and the successful scan refers to the same collision.
We do not project the perturbed weights until after forming a Cert. -/
namespace ParityCollision
open Lean.Grind ParityCode ParityLayout ParityBridge ParityBud ParityPad
  ParityPeelPass ParitySenderTrack ParitySenderPair ParitySenderReal
  ParitySenderCuts ParitySenderClose ParityUnperturb
variable {P Q F : Type} [Field F] [DecidableEq F]
  [IntModule Q] [LE Q] [LT Q] [DecidableEq Q]
  [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]

def lines (u : Input F P) := u.G ++ extra u

structure Collision (u : Input F P) (B B' : List Nat) (Q : Type)
    [IntModule Q] [LE Q] [LT Q] [DecidableEq Q] where
  N : List Nat
  N' : List Nat
  D : List Nat
  E : List Nat
  U : List Nat
  W : List Nat
  H : List Nat
  R : List Nat
  Z : List Nat
  old : List Nat
  new : List Nat
  gate : Nat → Gate Nat
  M : Nat → Nat → F
  K : Nat → Nat → F
  g : ParityGuard.Frame Nat Nat Q
  units : ParityUnits.Units g Nat
  graph : ParityBR.Graph Nat
  atlas : Atlas units graph
  dual : ParityTight.Dual graph (ParityNonzero.edge M (B++(D++U)) (N++(E++W))) Nat Q
  slots : Slots dual B' N' H R Z gate old new
  x : Nat
  y : Nat
  pts : List Nat
  found : ParitySenderScan.find atlas dual pts = some (x,y)
  diff : root units x ≠ root units y
  loc : Local atlas
  marks : Marks atlas
  real : Real atlas B (lines u)
  split : (path atlas x y).Perm ((R++U)++(Z++W))
  allReal : ends (lines u) ⊆ B++N
  rep : Represents (matrix u) u.rows B N (D++U) (E++W) M K

variable {u : Input F P} {B B' : List Nat} (z : Collision u B B' Q)

omit [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem hit : Hit z.atlas z.x z.y B (lines u) z.R z.U z.Z z.W :=
  ParitySenderScan.hit _ z.dual z.slots z.found z.diff z.loc z.marks z.real z.split

def After := ParityRound.Output z.dual (matrix u) u.rows z.M B z.N B' z.N' z.D z.E
    z.U z.W z.R z.Z (z.old.map z.gate)
    (ParityConnect.reserved z.dual.S z.gate (z.R++z.U) (z.Z++z.W) z.new)

theorem update (base : Basis (matrix u) u.rows B) :
    After z ∧ ParityDefect.AP1 B (z.R++z.Z) (lines u) ∧
    ParityDefect.defect B (lines u) = ParityDefect.defect B' (lines u) + 2 :=
  ParitySenderClose.round (hit z) z.slots base z.rep z.allReal

def Guarded :=
  ∀ t ∈ z.old.map z.gate, ParityShieldCarry.Guard z.M (B++(z.D++z.U)) (z.N++(z.E++z.W))
    (sep z.dual.S z.dual.q z.dual.cs) z.dual.h t

def Carried := ParityConnectJoint.jointResult z.dual (matrix u) u.rows B' z.N' z.H z.R z.Z
    (z.old.map z.gate) (ParityConnect.reserved z.dual.S z.gate (z.R++z.U) (z.Z++z.W) z.new)

theorem preserve (base : Basis (matrix u) u.rows B) : Guarded z → Carried z :=
  fun guard => ParityConnectJoint.joint (prepare (hit z) z.slots) guard (update z base).1

variable [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem last {sol rem : Pairs Nat} (z : Collision u B (ends sol) Q)
    (remEq : z.N' = ends rem) (sc : Scalars P) (π : Forget Q P)
    (base : Basis (matrix u) u.rows B)
    (keys : z.dual.cs = z.old++z.new)
    (part : (lines u).Perm (sol++rem))
    (same : ∀ j ∈ z.dual.cs, ∀ e ∈ lines u, z.dual.S j e.1 = z.dual.S j e.2)
    (prices : ∀ e ∈ lines u, π.map (ParityPivotDual.col (B++(z.D++z.U)) z.dual.h e.1 +
      ParityPivotDual.col (B++(z.D++z.U)) z.dual.h e.2) =
        ParityPenalty.extend (extra u) u.w (penalty u sc) e) :
    Approved u (answer u sc sol) ∧ u.right (answer u sc sol) := by
  let w := fun e : Nat × Nat => ParityPivotDual.col (B++(z.D++z.U)) z.dual.h e.1 +
      ParityPivotDual.col (B++(z.D++z.U)) z.dual.h e.2
  have a := hit z
  have b := board a.left a.right a.diff a.saved a.marks z.slots a.listed
  have p := prepare a z.slots
  have o := (update z base).1
  unfold After at o
  rw [remEq] at b p o
  have f := ParityConnectLast.closing (w:=w) b keys part same (fun _ _ => rfl)
  obtain ⟨cert⟩ := ParityClose.certificate z.dual p f o
  exact terminal π u sc cert prices

#print axioms hit
#print axioms update
#print axioms preserve
#print axioms last
end ParityCollision
