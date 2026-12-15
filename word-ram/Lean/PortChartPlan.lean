import PortChartWords

/-! Composable fixed-register setup scripts. The evaluator is used only in the proof: all costs refer to the compiled unary sequence. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {i j k l r c a b : Nat}


inductive Word where
  | set (d k : Nat)
  | copy (d i : Nat)
  | inc (d : Nat)
  | add (d i : Nat)
  | mul (d i j : Nat)

def Word.valid : Word → Bool
  | .add d i => decide (d≠i ∧ d<98 ∧ i<98)
  | .mul d i j => decide (d≠i ∧ d≠j ∧ d<98 ∧ i<98 ∧ j<98)
  | _ => true

def Word.cmd : Word → Cmd
  | .set d k => block [.lit d k]
  | .copy d i => block [.mov d i]
  | .inc d => block [.inc d]
  | .add d i => incBy d i
  | .mul d i j => mac d i j

def Word.write (x : Ctrl F P) : Word → Ctrl F P
  | .set d k => setI x d k
  | .copy d i => setI x d (x.index i)
  | .inc d => setI x d (x.index d+1)
  | .add d i => added x d (x.index i)
  | .mul d i j => multiplied x d j (x.index i)

def Word.fee (x : Ctrl F P) : Word → Nat
  | .add _ i => 4*x.index i+2
  | .mul _ i j => x.index i*(4*x.index j+5)+3
  | _ => 1

theorem Word.run (sc : Scalars P) (u : Input F P) (x : Ctrl F P) (w : Word) (h : w.valid=true) :
    Runs sc u w.cmd x (w.write x) (w.fee x) := by
  cases w with
  | set d k => exact straight _ _ _ [.lit d k]
  | copy d i => exact straight _ _ _ [.mov d i]
  | inc d => exact straight _ _ _ [.inc d]
  | add d i =>
    rw [valid,decide_eq_true_eq] at h
    exact incRun _ _ _ h.1 h.2.1 h.2.2
  | mul d i j =>
    rw [valid,decide_eq_true_eq] at h
    exact macRun _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

def plan : List Word → Cmd
  | [] => skip
  | w::ws => w.cmd ;;ₚ plan ws

def done (x : Ctrl F P) : List Word → Ctrl F P
  | [] => x
  | w::ws => done (w.write x) ws

def bill (x : Ctrl F P) : List Word → Nat
  | [] => 0
  | w::ws => w.fee x + bill (w.write x) ws

theorem planRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P) (ws : List Word)
    (h : ws.all Word.valid=true) : Runs sc u (plan ws) x (done x ws) (bill x ws) := by
  induction ws generalizing x with
  | nil => exact Runs.skip sc u x
  | cons w ws ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    exact (w.run sc u x h.1).seq (ih _ h.2)

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem unchanged (x : Ctrl F P) (ws : List Word) :
    (done x ws).field=x.field ∧ (done x ws).value=x.value ∧ (done x ws).result=x.result := by
  induction ws generalizing x with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons w ws ih =>
    rw [done]
    have e := ih (w.write x)
    cases w <;> exact e

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem key (x : Ctrl F P) (d v k : Nat) : (setI x d v).index k =
    if k=d then v else x.index k := rfl

end PortChart

