import PortChartGaugeOldReady

/-! Children are the nearest proper subcuts in the laminar mask order. The new donor and the tip are excluded; all interior child labels must be delegated by their direct child. -/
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

namespace Reopen
open ParityConnectGate (Below Laminar)
open ForestLine.Executable (Roster)
variable {g : ForestLine.Executable.Shelf F}

namespace Gauge
open ForestLine.Executable (Shelf)
open ForestLine.CutShear (triangle shifted)
open ParityProjection (perform turn clears)
open ParityTight (sep_symm)
variable {routes : Nat→List Nat} {origin : Lex P} {x y : Nat}

namespace Heritage
open ForestLine.Executable (Proposal)
open ParityPeelPass (Gate hull Secure Before fix legal same local_change)
open ParityPeelMixed (Away current)
open ParityBR (Graph)
variable {Q : Type} [IntModule Q] [LE Q] [LT Q] {d : Proposal F Q}
  {G : Graph Nat} {A M N : Nat→Nat→F} {rs X Y R C : List Nat}
  {p q : Gate Nat} {ps qs : List (Gate Nat)}

structure Child (w : Books P) (j k : Nat) : Prop where
  key : j∈w.cs
  ne : j≠k
  below : Below w.sets j k
  direct : ∀l∈w.cs,Below w.sets j l→Below w.sets l k→l=j ∨ l=k

def Eligible (g : Tray F) (w : Books P) (next : Nat→List Nat) (k r i : Nat) : Prop :=
  i∈g.axes ∧ w.sets k i=true ∧ i≠tip w k ∧ i≠r ∧
    ∀j,Child w j k→w.sets j i=true→i∈next j

omit [LE P] [DecidableLE P] [IntModule P] in
theorem Child.unique (lam : Laminar w.sets w.cs) (x : Child w j k) (y : Child w l k)
    (a : w.sets j i=true) (b : w.sets l i=true) : j=l := by
  rcases lam _ x.key _ y.key with jl|lj|nz
  · exact ((x.direct l y.key jl y.below).resolve_right y.ne).symm
  · exact (y.direct j x.key lj x.below).resolve_right x.ne
  exact False.elim (Bool.false_ne_true ((nz _ a).symm.trans b))

#print axioms Child.unique
end Heritage
end Gauge
end Reopen
end Exit
end PortChart

