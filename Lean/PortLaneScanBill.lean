import PortLaneScanRun
import FiveScanFast

/-! The exact controller charge follows the actual misses and optional
winner used by the algorithmic ledger. Unread candidate pairs are not
charged. The only additional body is a final empty-root sentinel. -/
namespace PortLaneScanBill
open Lean.Grind PortChart ParityCode
open PortLaneScanRun (Answer)
open FiveScan (Task lookup inspect)
set_option linter.unusedSectionVars false

variable {V K P F : Type} [Field F] [DecidableEq F] [IntModule P]
variable {a : Task V K P F}

def toOption : Answer (V×V) → Option (V×V)
  | .none => none
  | .hit e => some e

theorem either (es : List (V×V)) :
    toOption (Answer.find (lookup a) es)=(inspect a es).winner ∧
      PortLaneScanRun.Answer.visits (lookup a) es=(inspect a es).misses.length+1 := by
  induction es with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih =>
    by_cases z : lookup a e=0
    · simp [Answer.find,PortLaneScanRun.Answer.visits,inspect,z,ih.1,ih.2,Nat.add_comm]
    · simp [Answer.find,PortLaneScanRun.Answer.visits,inspect,z,toOption]

theorem paid (es : List (V×V)) :
    PortLaneScanRun.Answer.visits (lookup a) es≤
      (inspect a es).misses.length+(inspect a es).winner.toList.length+1 := by
  rw [(either (a:=a) es).2];omega

theorem exact (es : List (V×V)) :
    PortLaneScanRun.Answer.visits (lookup a) es=
      (inspect a es).misses.length+(inspect a es).winner.toList.length+
        (if (inspect a es).winner.isSome then 0 else 1) := by
  rw [(either (a:=a) es).2]
  cases (inspect a es).winner <;> simp

#print axioms either
#print axioms exact
end PortLaneScanBill
