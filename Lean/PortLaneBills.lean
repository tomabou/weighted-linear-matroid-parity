import PortLaneAtPC
import PortTaggedScanFee

/-! Scale the full compiled scan's actual read count into the existing
arithmetic-RAM packet price, including the empty test, initialization
and explicit return in the one fixed program. -/
namespace PortLaneBills
open Lean.Grind PortChart ParityCode
open PortDeadlineModel (HeapLayout)
open PortBill (physical)
open PortScanTariff (packet)
open TensorBlocks (Table)
open FiveStore (Store)
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {t : Table} {u : Input F P} {s : Store F}
  {D : Nat} {l : HeapLayout h} {origin : Ctrl F P}

theorem actual (a : PortLaneScene.Config t u s (physical u.n) (FiveBound.width u.n) D l origin)
    (pos : 0<u.n) (large : W≤physical u.n)
    (narrow : a.levels≤FiveIndexCost.depth W) (heap : h≤PortDeadlineBudget.height W)
    (reads : Nat) :
    (PortLaneScene.budget a+2)*(reads+1)+4 ≤ 6*(reads+1)*packet t u.n := by
  have main := PortTaggedScanFee.one t pos large narrow heap
  have small : 64≤packet t u.n := by unfold packet;omega
  have cost : PortLaneScene.budget a+6≤6*packet t u.n := by
    unfold PortLaneScene.budget PortTaggedScanFee.charge at *
    omega
  have amp := Nat.mul_le_mul_right (reads+1) cost
  have spare : 4≤4*(reads+1) := by omega
  rw [Nat.add_mul] at amp
  have eq : 6*packet t u.n*(reads+1)=6*(reads+1)*packet t u.n := by ac_rfl
  rw [eq] at amp
  rw [Nat.add_mul]
  omega

#print axioms actual
end PortLaneBills
