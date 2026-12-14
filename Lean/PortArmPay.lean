import PortArmRun
import PortPulsePay
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! One terminal invoice covering the actual destructive clip and
every absorbed owner, with no surplus reset charges. If the fold
neither inserts a normal rank nor displaces a donor, only the linear
scan surcharge remains. -/
namespace PortArmPay
open Lean.Grind PortBill PortPrefix
open ParityCode
open PortClip (normalFee sourceFee append whole arrangeFee)
open PortRankLedger (Billed)
open FiveBound (width)
open FiveStoreBudget (credit adds)
open RollKernel (Recipe)
open TensorBlocks (Table)
open PhaseMachine (Bill)
open PortPulseRetire (retired ops)
open PortChart.Exit.Sweeper.Evict (calls)
variable {F P : Type} {n m j k c b : Nat} {bill : Bill} {o : FiveStore.Op F}
  {ds : List Nat}

def minimum (a : Recipe .rect (2*k) (4*k+1)) := PortClipCharge.minimum a+2400

theorem startup (hn : 0<n) :
    arrangeFee n+850*physical n+25≤2000*physical n := by
  unfold arrangeFee PortArm.Donor.allowance PortArm.cost physical
  omega

theorem fixed (a : Recipe .rect (2*k) (4*k+1)) (hn : 0<n) (hc : minimum a≤c) (b : Nat) :
    arrangeFee n+850*physical n+25+normalFee a n b+1 ≤
      c*(physical n*width n+b*((physical n)^2+StencilRepeat.fee a (physical n))) := by
  have h1 : 1≤c := by unfold minimum at hc;omega
  have h2 : 256≤c := by unfold minimum at hc;omega
  have room := Nat.le_mul_of_pos_right (physical n) (FiveBound.width_pos hn)
  have src := PortClipCharge.linear hn
  have boot := startup hn
  unfold sourceFee at src
  have p := Nat.mul_le_mul_right (physical n*width n) hc
  have r := Nat.mul_le_mul_right (b*StencilRepeat.fee a (physical n)) h1
  have v := Nat.mul_le_mul_right (b*(physical n)^2) h2
  rw [minimum,PortClipCharge.minimum,Nat.add_mul,Nat.add_mul,Nat.add_mul] at p
  rw [Nat.one_mul] at r
  rw [normalFee,PortClip.cost,PortClip.amount,StencilEdit.fee,
    Nat.mul_add b,Nat.mul_left_comm b 256,Nat.mul_add b,Nat.mul_add c,Nat.mul_add c]
  omega

theorem variablePay (a : Recipe .rect (2*k) (4*k+1)) (hc : minimum a≤c)
    (n m j : Nat) :
    calls a (physical n) (width n) m j ≤
      c*((2*m)*(physical n*width n)+j*((physical n)^2+StencilRepeat.fee a (physical n))) := by
  have h1 : 1≤c := by unfold minimum at hc;omega
  have h2 : 256≤c := by unfold minimum at hc;omega
  have strength : 2*StencilEdit.factor a.tab+50≤2*c := by
    unfold minimum PortClipCharge.minimum at hc;omega
  have p := Nat.mul_le_mul_right (m*(physical n*width n)) strength
  have r := Nat.mul_le_mul_right (j*StencilRepeat.fee a (physical n)) h1
  have v := Nat.mul_le_mul_right (j*(physical n)^2) h2
  rw [Nat.one_mul] at r
  rw [calls,Nat.mul_left_comm m,Nat.mul_assoc 2 m,Nat.mul_add j,Nat.mul_left_comm j 256,
    Nat.mul_add j,Nat.mul_add c,Nat.mul_add c,←Nat.mul_assoc c 2,Nat.mul_comm c 2]
  omega

theorem costPart (h : bill.factors=1+2*m ∧ bill.rebuilds=b+j) (n R c deg : Nat) :
    c*(physical n*width n+b*((physical n)^2+R))+
    c*((2*m)*(physical n*width n)+j*((physical n)^2+R)) ≤
      cost bill (PortFuel.prices n c deg R) := by
  have margin : c ≤ PortAdaptive.factor c deg n :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
  rw [PortFuel.scale,←Nat.mul_add]
  apply Nat.mul_le_mul margin
  simp only [cost,Bill.price,PortBill.rent,h.1,h.2,Nat.add_mul,Nat.one_mul]
  omega

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [Std.IsLinearOrder P] [OrderedAdd P] {v : Book F P}

theorem due (h : Billed n v (retired (append v o b) ds j) bill) (one : credit o=1) :
    bill.factors=1+2*ds.length ∧ bill.rebuilds=b+j := by
  rcases h with e|e <;> rw [e] <;>
    change adds ((v.log.edits++[o])++ops F ds)-adds v.log.edits=1+2*ds.length ∧
      v.resets+b+j-v.resets=b+j <;>
    simpa [adds,one,Nat.add_assoc] using (PortPulseRetire.credits F ds)

theorem normal (a : Recipe .rect (2*k) (4*k+1)) (hn : 0<n) (hc : minimum a≤c)
    (deg : Nat) (one : credit o=1) (h : Billed n v (retired (append v o b) ds j) bill) :
    whole a n ds.length (normalFee a n b) j+1≤
      cost bill (PortFuel.prices n c deg (StencilRepeat.fee a (physical n))) := by
  apply Nat.le_trans _ (costPart (due h one) n _ c deg)
  have e := fixed a hn hc b
  have r := variablePay a hc n ds.length j
  unfold whole PortArm.Donor.fee;omega

theorem source (a : Recipe .rect (2*k) (4*k+1)) (hn : 0<n) (hc : minimum a≤c)
    (deg : Nat) (h : Billed n v (retired v ds j) bill) :
    whole a n ds.length (sourceFee n) j+1≤2400*physical n+
      cost bill (PortFuel.prices n c deg (StencilRepeat.fee a (physical n))) := by
  have m : PortPulseRetire.minimum a≤c := by
    unfold minimum PortClipCharge.minimum at hc
    unfold PortPulseRetire.minimum;omega
  have old := PortPulseRetire.funded a hn m deg (PortPulseRetire.due h)
  have src := PortClipCharge.linear hn
  have boot := startup hn
  unfold whole PortArm.Donor.fee;omega

#print axioms normal
#print axioms source
end PortArmPay
