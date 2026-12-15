import PortChartSweepCabinet

/-! Executable accumulator for side data of the accelerated transition. The handler observes the actual post-pulse state before each structural mutation, never a postulated successor. -/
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
open Potential (rank)
variable [Std.IsLinearOrder P] [OrderedAdd P]
variable {xs : List Nat}

variable [DecidableEq P] {X : Type}

def record (op : Frontline F P → Books P → X → X) (sc : Scalars P) :
    Nat → Frontline F P → Books P → X → X
  | 0,_,_,x => x
  | n+1,s,w,x =>
    let q := poll sc s w
    match q.1.next with
    | none => x
    | some z => record op sc n (mend q.1 z) (q.2.next q.1) (op q.1 q.2 x)

structure Hook (sc : Scalars P) (u : Input F P) (op : Frontline F P → Books P → X → X)
    (I : Frontline F P → Books P → X → Prop) : Prop where
  clock : ∀ {s : Frontline F P} {w : Books P} {δ : Lex P} {x : X},
    OpenPhase sc u s w → Cabinet s w → Season s w → I s w x →
    Closed s.desk.s.g s.desk.shelf.M →
    s.desk.timed (w.cap s.desk s.mark) sc=some δ → 0<δ →
    I (s.shift δ) (w.tick s.desk s.mark δ) x
  next : ∀ {s y : Frontline F P} {w : Books P} {x : X},
    OpenPhase sc u s w → Cabinet s w → Season s w → I s w x →
    Clear s → s.next=some y → I y (w.next s) (op s w x)
  sweep : ∀ {s z : Frontline F P} {w : Books P} {x : X},
    OpenPhase sc u s w → Cabinet s w → Season s w → I s w x →
    Pass sc u w s (order s) z → I z w x

end Sweeper
end Exit
end PortChart
