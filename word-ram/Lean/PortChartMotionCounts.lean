import PortChartMotionJourney

/-! Indexed trace version: only actual same-clock mutations count, not the final failed scan or the scalar clock movement. -/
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

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P]
inductive Counts (sc : Scalars P) (u : Input F P) :
    Frontline F P → Books P → Frontline F P → Books P → Nat → Prop
  | zero {s : Frontline F P} {w : Books P} {z : Frontline F P} (old : Station sc u s w) (step : s.next=some z) :
      Counts sc u s w z (w.next s) 1
  | move {s : Frontline F P} {w : Books P} {δ : Lex P} (old : Station sc u s w) (closed : Closed s.desk.s.g s.desk.shelf.M)
      (timed : s.desk.timed (w.cap s.desk s.mark) sc=some δ) (pos : 0<δ) :
      Counts sc u s w (s.shift δ) (w.tick s.desk s.mark δ) 0
  | refl (s : Frontline F P) (w : Books P) : Counts sc u s w s w 0
  | trans {s : Frontline F P} {w : Books P} {z : Frontline F P} {u₁ : Books P} {y : Frontline F P} {u₂ : Books P}
      {n m : Nat} (l : Counts sc u s w z u₁ n) (r : Counts sc u z u₁ y u₂ m) :
      Counts sc u s w y u₂ (n+m)


theorem Counts.journey {n : Nat} (h : Counts sc u s w z u₁ n) :
    Journey sc u s w z u₁ := by
  induction h with
  | zero h e => exact .zero h e
  | move h c e p => exact .move h c e p
  | refl => exact .refl _ _
  | trans _ _ l r => exact .trans l r

#print axioms Counts.journey
end Exit
end PortChart
