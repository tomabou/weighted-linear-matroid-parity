import WordFieldDonorSweepMeter
import PortChartGaugeAction

/-! Sum the actual restart-visit tariffs. The rebuild debit depends on
the accumulated physical field width, not the number of examined
donors. This is the quantitative contact term in the final phase bill. -/
namespace WordRAM.FieldCPU.DonorScan
open RollKernel (Recipe)
open PortBill (physical)
open FiveBound (width)
open PortChart.Exit.Reopen.Gauge.Device (tariff charge rate)
set_option maxHeartbeats 1400000

variable {l n c r v y : Nat}

theorem tariffSum (a : Recipe .rect (2*l) (4*l+1)) (n c deg : Nat) (js : List Nat) :
    (js.map (tariff a n c deg)).sum=charge a n c deg js.length js.sum := by
  induction js with
  | nil=>simp [PortChart.Exit.Reopen.Gauge.Device.rate]
  | cons j js ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
    have one : tariff a n c deg j=charge a n c deg 1 j := rfl
    rw [one]
    simp only [PortChart.Exit.Reopen.Gauge.Device.rate]
    ring

theorem rankPhase (a : Recipe .rect (2*l) (4*l+1)) (hn : 0<n) (deg : Nat) (js : List Nat)
    (runs : PayWidth (width n) v js y) (v0 : v≤width n)
    (cnt : js.length≤physical n) (rect : StencilRepeat.fee a (physical n)≤r*(n*n)) :
    (js.map (tariff a n c deg)).sum≤
      PortAdaptive.factor c deg n*((532480+129*r)*(n*n*width n)) := by
  have pos := FiveBound.width_pos hn
  have mult := rebuilds runs hn v0 cnt
  have jr : js.sum≤129*width n := by omega
  have sq : (physical n)^2+StencilRepeat.fee a (physical n)≤(4096+r)*(n*n) := by
    have e : (physical n)^2=4096*(n*n) := by unfold physical;ring
    rw [e,Nat.add_mul]
    omega
  have p := Nat.mul_le_mul cnt (show physical n*width n≤physical n*width n from Nat.le_refl _)
  have q := Nat.mul_le_mul jr sq
  unfold physical at p
  rw [show 64*n*(64*n*width n)=4096*(n*n*width n) by ring] at p
  change js.length*(physical n*width n)≤4096*(n*n*width n) at p
  rw [show 129*width n*((4096+r)*(n*n))=(528384+129*r)*(n*n*width n) by ring] at q
  rw [tariffSum,PortChart.Exit.Reopen.Gauge.Device.rate]
  exact Nat.mul_le_mul_left _ (by rw [show (532480+129*r)*(n*n*width n)=
      4096*(n*n*width n)+(528384+129*r)*(n*n*width n) by ring];omega)

theorem ordinaryExtras {ls : List Nat} (count : ls.length≤physical n)
    (bounded : ∀s∈ls,s≤physical n) :
    (ls.map (extraTouch n)).sum≤(19+617*physical n)*physical n := by
  have accumulate (ls : List Nat) (bounded : ∀s∈ls,s≤physical n) :
      (ls.map (extraTouch n)).sum≤(19+617*physical n)*ls.length := by
    induction ls with
    | nil=>simp
    | cons l ls ih =>
      have a := bounded l List.mem_cons_self
      have b := ih (fun k h=>bounded k (.tail _ h))
      simp only [extraTouch,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one] at *
      omega
  exact Nat.le_trans (accumulate ls bounded) (Nat.mul_le_mul_left _ count)

#print axioms rankPhase
#print axioms ordinaryExtras
end WordRAM.FieldCPU.DonorScan
