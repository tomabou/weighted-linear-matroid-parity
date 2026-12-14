import PortFreshBank
import PortChartGaugeControl

namespace PortFreshBank
open ParityCode
open TensorBlocks (Table)
open StencilPort (header)
open PortGauge.Reroll (control controlEq)
open PortBill (lines physical)
open ParityPriceDigits (count)
open PortChart (extent positions queueBase flags archive)

variable {F P : Type}

theorem controlBound (t : Table) (u : Input F P) (fit : u.m≤u.n) :
    top t u+1<control t u.n+17 := by
  rw [controlEq]
  unfold top base cap PortFreshPairs.quota extent positions queueBase flags archive physical lines count
  unfold Input.n at fit ⊢
  omega

theorem controlWide (t : Table) (n : Nat) (wide : 128≤header t) :
    128≤control t n+17 := by
  rw [controlEq]
  omega

#print axioms controlBound
#print axioms controlWide
end PortFreshBank
