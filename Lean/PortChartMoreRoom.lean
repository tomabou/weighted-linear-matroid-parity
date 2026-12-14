import PortChartReserve

/-! Recover unused caller banks from the current allocation without a rebase. The room already accounts for every queue and slot word; no assumption that n and m are proportional. -/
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
theorem Job.moreRoom (D : Job F P) (ht : D.header=StencilPort.header t) {k : Nat}
    (hk : k+1≤D.u.m) : extent t D.u+D.N+k*span D.u+248 ≤ D.base := by
  have bound : (k+1)*span D.u≤D.E := Nat.mul_le_mul_right _ hk
  rw [Nat.succ_mul] at bound
  have small : 2*count D.u≤span D.u := by have := D.launch;unfold span;omega
  unfold extent positions queueBase flags archive Job.base Job.N
  rw [ht];omega

theorem Job.tripleRoom (D : Job F P) (ht : D.header=StencilPort.header t) :
    extent t D.u+D.N+3*span D.u+248 ≤ D.base :=
  D.moreRoom ht D.start.large

theorem Job.rosterRoom (D : Job F P) (ht : D.header=StencilPort.header t) (rank : 65≤D.u.m) :
    extent t D.u+D.N+D.N+248 ≤ D.base := by
  have h := D.moreRoom ht (k:=64) rank
  unfold span Job.N at *
  omega

end PortChart
