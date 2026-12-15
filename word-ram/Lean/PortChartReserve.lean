import PortChartPositions

/-! Caller-owned space beyond the persistent archive, consumed queue, sentinel and even-endpoint slot map. The full N-word reserve holds already at the first resident chart. -/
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


open TensorBlocks (Table)
variable {t : Table}

theorem Job.extraRoom (D : Job F P) (ht : D.header=StencilPort.header t) :
    extent t D.u+D.N+248 ≤ D.base := by
  have launch := D.launch
  have spanHi : span D.u≤D.E := Nat.le_mul_of_pos_left _ D.legal.1
  unfold span at spanHi
  unfold extent positions queueBase flags archive Job.base Job.N
  rw [ht]
  omega

end PortChart
