import PortStripsTarget
import PortShadowDispatch

/-! Reserve one secondary tariff per completed augmentation. This
slot pays the actual mask/dual replay supplement and a bounded number
of full sparse/coordinate rebuilds. No assertion about hidden work is
made: the caller has to prove its measured instruction inequality. -/
namespace PortEpoch
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical Word
open PortBill (physical cost ceiling resetLimit)
open PortPrefix (Certified Extends Book spent diff size tab)

open PortTracked (body front back)
open PortController (step join)
open PortResidual (period tariff monotone)
open PortDispatchLedger (kernel)
open PortDispatchSteps (total)
open RollKernel (Recipe)
open TensorBlocks (Table)
open FiveBound (width)
open StencilPort (header)
open PortGauge.Trim (dualSupplement squareFee passFee)

set_option maxHeartbeats 2800000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false
variable {K fuel deg n extra reject ret : Nat} {a : Recipe .rect (2*K) (4*K+1)}


def mass (n : Nat) := physical n*(physical n*width n)
def preFee (n : Nat) := 1600*mass n
def reserve (a : Recipe .rect (2*K) (4*K+1)) (n fuel deg extra : Nat) :=
  preFee n+dualSupplement a n fuel deg+extra*mass n

def threshold (a : Recipe .rect (2*K) (4*K+1)) (extra : Nat) :=
  max (max (PortStrips.threshold a) (PortGauge.Trim.minimum a))
    (StencilPivotBuild.price a.tab+7000+extra)

def pocket (n : Nat) : PhaseMachine.Bill :=
  ⟨(physical n)^2,3*physical n,3*physical n/width n,0⟩

theorem pocketBound (n : Nat) : (pocket n).LE (ceiling n) := by
  refine ⟨by simp only [pocket,ceiling];omega,
    by simp only [pocket,ceiling];omega,?_,Nat.zero_le _⟩
  exact Nat.le_trans (Nat.div_le_div_right (by omega : 3*physical n≤4*physical n))
    (Nat.le_add_right _ _)

theorem quadratic (hn : 0<n) (hc : threshold a extra≤fuel) (deg : Nat) :
    preFee n + (PortTwin.Masks.ceiling n+1 + (squareFee a.tab n+(118*physical n+43)))
        + extra*mass n ≤
      PortAdaptive.factor (total a fuel) deg n * ((physical n)^2*width n) := by
  have lim : StencilPivotBuild.price a.tab+7000+extra≤PortAdaptive.factor (total a fuel) deg n :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) hc) (Nat.le_trans
      (show fuel≤total a fuel by unfold total;omega) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))))
  have pos : 1≤physical n := by unfold physical;omega
  have high := Nat.le_mul_of_pos_right (physical n) pos
  have room : physical n*physical n≤mass n := Nat.mul_le_mul_left _
    (Nat.le_mul_of_pos_right _ (FiveBound.width_pos hn))
  have base : (physical n)^2*width n=mass n := by rw [Nat.pow_two,Nat.mul_assoc];rfl
  rw [base]
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ lim)
  unfold preFee PortTwin.Masks.ceiling squareFee
  change 1600*mass n+(2200*(physical n*physical n)+1+
    ((StencilPivotBuild.price a.tab+3000)*mass n+(118*physical n+43)))+extra*mass n≤_
  simp only [Nat.add_mul]
  omega

theorem available (hn : 0<n) (hc : threshold a extra≤fuel) (deg : Nat) :
    reserve a n fuel deg extra≤cost (pocket n) (tariff a fuel deg n) := by
  have q := quadratic hn hc deg
  have cap : PortAdaptive.factor fuel deg n≤PortAdaptive.factor (total a fuel) deg n :=
    Nat.mul_le_mul_right _ (by unfold total;omega)
  have h := Nat.mul_le_mul_right
    (3*physical n*(physical n*width n)+(3*physical n/width n)*((physical n)^2+kernel a n)) cap
  unfold reserve dualSupplement passFee
  rw [PortChart.Exit.Reopen.Gauge.Device.rate,tariff,PortFuel.scale]
  simp only [cost,pocket,PortBill.rent,PhaseMachine.Bill.price,Nat.zero_mul,Nat.add_zero]
  rw [Nat.add_assoc ((physical n)^2*width n),Nat.mul_add (PortAdaptive.factor (total a fuel) deg n) ((physical n)^2*width n)]
  unfold kernel at *
  omega

theorem periodCap (hn : 0<n) (hc : threshold a extra≤fuel) (deg : Nat) :
    reserve a n fuel deg extra≤period a fuel deg n :=
  Nat.le_trans (available hn hc deg) (monotone (pocketBound n) _)

#print axioms quadratic
#print axioms available
#print axioms periodCap
end PortEpoch
