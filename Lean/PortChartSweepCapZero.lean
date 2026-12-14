import PortChartSweepRun

/-! Immediate probes may force the fast scan clock to zero by an explicit zero cap. Without a cap, all candidate times are strictly positive. This is not a claim that a time scan decides whether the instant contacts exist. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open ForestLine.Executable.Desk (Response)
open ParityGuard (Closed)
open ParityDefect (single defect)
variable {s z y : Frontline F P} {u₁ u₂ : Books P} {response : Response}

namespace Sweeper
variable [Std.IsLinearOrder P] [OrderedAdd P]

theorem zeroClock (box : a.shelf.Sparse) (sc : Scalars P) : a.timed (some 0) sc=some 0 := by
  apply (Desk.exactly box).mpr
  have z : (0:Lex P)+0=0 := by grind only
  rw [z]
  refine ⟨.inl rfl,?_⟩
  intro t fire
  rcases fire with cap | ⟨i,j,c,r,_⟩
  · rw [←Option.some.inj cap]; exact Std.le_refl _
  have := c.2.1
  have := ParityGuard.visible c
  grind only

theorem zeroReceipt (box : a.shelf.Sparse) (sc : Scalars P) :
    (FiveScan.run (a.task (some 0))).time=some 0 := by
  have e := Desk.receipt box (zeroClock box sc)
  have z : (0:Lex P)+0=0 := by grind only
  rwa [z] at e

theorem uncappedPositive (box : a.shelf.Sparse) (m : a.timed none sc=some δ) :
    0<δ := by
  rcases ((Desk.exactly box).mp m).1 with cap | ⟨i,j,c,r,_⟩
  · contradiction
  have := c.2.1
  have := ParityGuard.visible c
  grind only

#print axioms zeroClock
#print axioms zeroReceipt
#print axioms uncappedPositive
end Sweeper
end Exit
end PortChart

