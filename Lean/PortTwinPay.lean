import PortTwinRun
import PortPulsePay
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Tag 3 has two credit lanes per touched key. Their ordinary
factor tariff also leaves an explicit per-key allowance for reading
the old matching. The one-time cursor setup is kept separate when
the list is empty. -/
namespace PortTwin
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)
open PortGauge.Deck (Gap Guard Anchor Saved Changes Still Focus Source Copy key steer steerFee)
open StencilGaugeLane (flags)
open ParityPeelPass (Gate)
open ParityInstall (Tags write build)
open PortChart.Replay (Untouched)
set_option maxHeartbeats 1900000
set_option maxRecDepth 6300
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {N M A J E k i j n : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {s s₁ s₂ : Store F} {l : Nat}
    {col rev : Bool}

open PhaseMachine (Bill)
open PortBill (cost)
variable {bill : Bill} {c d : Nat}

def minimum (B : Recipe .rect (2*l) (4*l+1)) :=
  StencilClipBuild.factor B.tab+StencilEdit.factor B.tab+1200

theorem baseRate (B : Recipe .rect (2*l) (4*l+1)) (hn : 0<n) (hc : minimum B≤c) :
    (2*halfFee B n 0+10)+1800*(physical n*width n) ≤ c*(2*(physical n*width n)) := by
  have room := Nat.le_mul_of_pos_right (physical n) (FiveBound.width_pos hn)
  have hp : 0<physical n := Nat.mul_pos (by decide : 0<64) hn
  have q := Nat.mul_le_mul_right (physical n * width n) hc
  rw [minimum,Nat.add_mul,Nat.add_mul] at q
  unfold halfFee PortClip.amount readFee steerFee StencilEdit.fee
  rw [Nat.zero_mul,Nat.mul_left_comm c 2,Nat.mul_comm (physical n) 11,
    Nat.mul_comm (physical n) 15]
  omega

theorem funded (B : Recipe .rect (2*l) (4*l+1)) (hn : 0<n) (hc : minimum B≤c) (deg : Nat)
    (h : bill.factors=2*d ∧ bill.rebuilds=j) :
    amount B n d j+1800*(d*(physical n*width n)) ≤
      cost bill (PortFuel.prices n c deg (StencilRepeat.fee B (physical n))) := by
  apply Nat.le_trans _ (PortPulseRetire.costPart h n _ c deg)
  have r := Nat.mul_le_mul_left d (baseRate B hn hc)
  rw [Nat.mul_add,Nat.mul_left_comm d 1800,Nat.mul_left_comm d c,Nat.mul_left_comm d 2,
    ←Nat.mul_assoc 2] at r
  have h1 : 1≤c := by unfold minimum at hc;omega
  have h2 : 256≤c := by unfold minimum at hc;omega
  have b := Nat.mul_le_mul_right (j*StencilRepeat.fee B (physical n)) h1
  have q := Nat.mul_le_mul_right (j*(physical n)^2) h2
  rw [Nat.one_mul] at b
  rw [amount,expense,Nat.mul_add j,Nat.mul_left_comm j 256,Nat.mul_add j,Nat.mul_add c,Nat.mul_add c]
  omega

theorem pay (B : Recipe .rect (2*l) (4*l+1)) (hn : 0<n) (hc : minimum B≤c) (deg : Nat)
    (h : bill.factors=2*d ∧ bill.rebuilds=j) (active : 0<d) :
    fee B n d j+1700*(d*physical n) ≤
      cost bill (PortFuel.prices n c deg (StencilRepeat.fee B (physical n))) := by
  have room := Nat.mul_le_mul_left d (Nat.le_mul_of_pos_right (physical n) (FiveBound.width_pos hn))
  have hp : 0<physical n := Nat.mul_pos (by decide : 0<64) hn
  have start := Nat.le_mul_of_pos_left (physical n) active
  have f := funded B hn hc deg h
  rw [fee,steerFee,Nat.mul_comm (physical n) 15]
  omega

#print axioms baseRate
#print axioms funded
#print axioms pay
end PortTwin

