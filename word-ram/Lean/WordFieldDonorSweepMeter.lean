import WordFieldDonorPrepared
import PortChartGaugeTariff

/-! The exact native touch charge is the established linear rank-edit
tariff plus explicit ordinary instructions for selection, stamping and
archive. Residual matrix width amortizes the flush charge across all
actual touches, regardless of which pivots flush. -/
namespace WordRAM.FieldCPU.DonorScan
open RollKernel (Recipe)
open PortBill (physical)
open PortChart.Exit.Reopen.Gauge.Device (required tariff fullFee)
set_option maxHeartbeats 1600000

variable {l n j c : Nat}

def extraTouch (n len : Nat) := 19+17*len+600*physical n

theorem touchBill (a : Recipe .rect (2*l) (4*l+1)) (hn : 0<n)
    (h : required a≤c) (degree len : Nat) (bound : len≤physical n) :
    11+len*itemFee a.tab n+PortGauge.amount a n j+3+(5+600*physical n)
      ≤ tariff a n c degree j+extraTouch n len := by
  have e:=fullFee a hn bound h degree j
  unfold PortGauge.Seek.fee at e
  unfold extraTouch itemFee
  have s : len*(PortGauge.Seek.charge a.tab (FiveBound.width n)+37)=
      len*(PortGauge.Seek.charge a.tab (FiveBound.width n)+20)+17*len := by ring
  rw [s]
  omega

/-- Store a potential certificate for the genuine sequence of pivots,
including those that incur no rebuild. -/
inductive PayWidth (w : Nat) : Nat→List Nat→Nat→Prop where
  | done (v : Nat) : PayWidth w v [] v
  | step {v x y j : Nat} {ls : List Nat} (one : j*w+x≤v+1) (rest : PayWidth w x ls y) :
      PayWidth w v (j::ls) y

theorem PayWidth.sum {w v y : Nat} {ls : List Nat} (a : PayWidth w v ls y) :
    ls.sum*w+y≤v+ls.length := by
  induction a with
  | done v =>
    simp
  | @step v x y j ls one rest ih =>
    simp only [List.sum_cons,List.length_cons,Nat.add_mul]
    omega

theorem rebuilds {n v y : Nat} {ls : List Nat} (a : PayWidth (FiveBound.width n) v ls y)
    (hn : 0<n) (fit : v≤FiveBound.width n) (count : ls.length≤physical n) :
    ls.sum≤1+128*FiveBound.width n := by
  have w := FiveBound.width_pos hn
  have e := a.sum
  have max : n≤FiveBound.width n*FiveBound.width n := by
    simpa only [Nat.pow_two] using FiveBound.width_cover n
  have hi := Nat.mul_le_mul_left 64 max
  have eq : (1+128*FiveBound.width n)*FiveBound.width n=
      FiveBound.width n+128*(FiveBound.width n*FiveBound.width n) := by ring
  apply Nat.le_of_mul_le_mul_right _ w
  rw [eq]
  unfold physical at count
  omega

#print axioms touchBill
#print axioms rebuilds
end WordRAM.FieldCPU.DonorScan
