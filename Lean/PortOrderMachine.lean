import PortPriorityDecode
import PortRoleAddress

/-! Unary, fixed-code register calculations on the scan prelude.
No arithmetic or indirection is a zero-cost WHILE macro. -/
namespace PortOrder
open Lean.Grind ParityCode ParityMachine
open PortChart hiding key read
open PortChart.Replay (hop hopRun jumped)
open PortPivot (phase2 lead trail)
open PortBill (physical)
open PortLaunch.Records (base ptr)
open TensorBlocks (Table)
open StencilPort (header)
open PortScanArena (Arena)
open ParityPriceDigits (count)
open PortRoster (Slot)
open ParityGuard (Role)
open ForestLine.Executable (Desk)
open FiveScanIndex (Tree items depth)
open PortRecordBank (Trees)
open PortScanTariff (packet)
open PortZero (lanes audience root)
set_option maxHeartbeats 2200000
set_option maxRecDepth 6700
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
    {i j k l n m h b d s p q N R : Nat}

inductive Word where
  | lit (d k : Nat)
  | mov (d s : Nat)
  | inc (d : Nat)
  | dec (d : Nat)
  | plus (d s w : Nat)

namespace Word
def cmd : Word → Cmd
  | .lit d k => block [.lit d k]
  | .mov d s => block [.mov d s]
  | .inc d => block [.inc d]
  | .dec d => block [.dec d]
  | .plus d s w => hop d s w

def eval (x : Ctrl F P) : Word → Ctrl F P
  | .lit d k => setI x d k
  | .mov d s => setI x d (x.index s)
  | .inc d => setI x d (x.index d+1)
  | .dec d => setI x d (x.index d-1)
  | .plus d s w => jumped x d w (x.index s)

def fee (x : Ctrl F P) : Word → Nat
  | .plus _ s w => x.index s*(w+3)+2
  | _ => 1

def okay : Word → Bool
  | .plus d s _ => decide (d≠s ∧ d≠11 ∧ s≠11)
  | _ => true

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P} {D : Job F P} {a : Desk F P} {trees : Trees}

theorem run (sc : Scalars P) (u : Input F P) (x : Ctrl F P) (w : Word)
    (ok : w.okay) : Runs sc u w.cmd x (w.eval x) (w.fee x) := by
  cases w with
  | lit d k => exact straight sc u x [.lit d k]
  | mov d s => exact straight sc u x [.mov d s]
  | inc d => exact straight sc u x [.inc d]
  | dec d => exact straight sc u x [.dec d]
  | plus d s w =>
    simp only [okay,decide_eq_true_eq] at ok
    exact hopRun sc u x d s w ok.1 ok.2.1 ok.2.2
end Word

def commands : List Word → Cmd
  | [] => skip
  | w :: ws => w.cmd ;;ₚ commands ws

def endAt (x : Ctrl F P) : List Word → Ctrl F P
  | [] => x
  | w :: ws => endAt (w.eval x) ws

def price (x : Ctrl F P) : List Word → Nat
  | [] => 0
  | w :: ws => w.fee x + price (w.eval x) ws

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P} {D : Job F P} {a : Desk F P} {trees : Trees}

theorem commandsRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P) (ws : List Word)
    (ok : ws.all Word.okay) : Runs sc u (commands ws) x (endAt x ws) (price x ws) := by
  induction ws generalizing x with
  | nil => exact Runs.skip _ _ _
  | cons w ws ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    exact (Word.run sc u x w ok.1).seq (ih _ ok.2)

#print axioms commandsRun
end PortOrder
