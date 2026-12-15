import PortChartMotionRunner
import PortCountBound

/-! Unconditional first actual forward search to a cross-root contact, starting in the physical initialized chart. Quadratic operator count, not a final arithmetic bound. -/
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

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

def fence (s : Frontline F P) : Nat := (3*s.width+1)*(7*s.width+1)

theorem OpenPhase.contact (h : OpenPhase sc u s w) :
    let q := chase sc (fence s) s w
    Journey sc u s w q.1 q.2 ∧ OpenPhase sc u q.1 q.2 ∧ Contact q.1 ∧
      q.1.width ≤ 7*s.width := by
  have go := h.arrive (fence s) (fun _ _ _ c=>Nat.le_of_lt (c.sharp h.forward))
  obtain ⟨_,p,_,_⟩ := h.track (fence s)
  exact ⟨go.1,go.2.1,go.2.2,p.widthBound h.forward⟩

theorem fromPhysicalContact {T : TensorBlocks.Table} {program : Cmd} {D : Job F P}
    {x : Ctrl F P} (h : PortWeighted.Started T program D x) :
    let s := PortLaunch.frontline D.u D.sc T x
    let w := initial D.u x
    let q := chase D.sc (fence s) s w
    Journey D.sc D.u s w q.1 q.2 ∧ OpenPhase D.sc D.u q.1 q.2 ∧ Contact q.1 ∧
      q.1.width ≤ 7*s.width :=
  (OpenPhase.actual h).contact

#print axioms OpenPhase.contact
#print axioms fromPhysicalContact
end Exit
end PortChart
