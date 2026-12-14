import PortLaneSafeStep
import PortLaneTag

/-! Stored row and direct flags are decoded once and then the selected
deadline branch follows the result of the actual tape comparison. -/
namespace PortLaneTaggedReady
open Lean.Grind PortChart ParityCode ParityMachine
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x y : Ctrl F P}

theorem run {a b : Cmd} {direct : Bool} {n : Nat}
    (zero : x.index 65=0) (mode : x.index 85=direct.toNat)
    (execute : Runs sc u (if direct then a else b) x y n) :
    Runs sc u (fork (.le 85 65) b a) x y (n+2) := by
  cases direct
  · have yes : test x (.le 85 65) := by simp [test,mode,zero]
    exact (Runs.yes yes execute a).mono (by omega)
  · have no : ¬test x (.le 85 65) := by simp [test,mode,zero]
    exact (Runs.no no execute b).mono (by omega)

#print axioms run
end PortLaneTaggedReady
