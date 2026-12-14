import PortCueControllerFee
/-! Price a bounded linear tail at an actual positive-rank birth only. No
archive-reload cost is charged to clocks, and no cue need be present. -/
namespace PortCue
open Lean.Grind ParityCode ParityPrice ParityRectRun
open PortBill (physical cost)
open PortPrefix (Book Certified Extends diff spent)
open PortClip (normalFee whole append)
open PortPulseRetire (retired)
open FiveStoreBudget (credit)
open RollKernel (Recipe)
open PhaseMachine (Bill)
open PortChart.Exit.Sweeper.Driver (price)
open PortChart (Cmd)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {k n c b γ : Nat} {ds : List Nat} {v w z : Book F P} {op : FiveStore.Op F} {bill : Bill}
  {u : Input F P} {sc : Scalars P}

def archiveMinimum (a : Recipe .rect (2*k) (4*k+1)) (J : Nat) :=
  minimum a+J

theorem archiveFund (a : Recipe .rect (2*k) (4*k+1)) (hn : 0<n)
    (J : Nat) (hc : archiveMinimum a J≤c) (deg : Nat) (one : credit op=1)
    (receipt : PortRankLedger.Billed n v (retired (PortClip.append v op b) ds γ) bill) :
    2242*physical n+522+whole a n ds.length (normalFee a n b) γ+
      1024*physical n+J*physical n+2 ≤ cost bill (PortResidual.tariff a c deg n) := by
  let c₀ := PortArmPay.minimum a
  let charge := physical n*FiveBound.width n+
    b*((physical n)^2+StencilRepeat.fee a (physical n))
  have enough : c₀+(4096+J)≤c := by
    have e := Nat.le_trans (Nat.add_le_add_right (Nat.le_max_left _ _) J) hc
    simpa only [Nat.add_assoc] using! e
  have c0 : c₀≤c := by omega
  have lo := Nat.le_mul_of_pos_right (physical n) (FiveBound.width_pos hn)
  have m : 64≤physical n := by unfold physical;omega
  have add : 2242*physical n+522+1024*physical n+J*physical n+1≤(4096+J)*charge := by
    have extra := Nat.mul_le_mul_left J (Nat.le_trans lo
      (Nat.le_add_right _ (b*((physical n)^2+StencilRepeat.fee a (physical n)))))
    rw [Nat.add_mul]
    unfold charge
    rw [Nat.mul_add]
    omega
  have gap := Nat.mul_le_mul_right charge enough
  rw [Nat.add_mul] at gap
  have fixed := PortArmPay.fixed a hn (c:=c₀) (Nat.le_refl _) b
  have varied := PortArmPay.variablePay a c0 n ds.length γ
  have accepted := PortArmPay.costPart (PortArmPay.due receipt one) n
    (StencilRepeat.fee a (physical n)) c deg
  rw [PortResidual.tariff,PortDispatchSteps.split]
  unfold PortDispatchLedger.kernel
  unfold whole PortArm.Donor.fee
  change _≤_ at accepted
  change PortClip.arrangeFee n+850*physical n+25+normalFee a n b+1≤c₀*charge at fixed
  change c*charge+_≤_ at accepted
  omega

theorem archivePay (a : Recipe .rect (2*k) (4*k+1)) (hn : 0<n)
    (J : Nat) (hc : archiveMinimum a J≤c) (deg : Nat) (one : credit op=1)
    (old : Certified u.m n v)
    (mid : Certified u.m n (retired (PortClip.append v op b) ds γ))
    (now : Certified u.m n z)
    (more : Extends (retired (PortClip.append v op b) ds γ) z)
    (len : Nat)
    (sweep : len=0 ∨ price a.tab (FiveBound.width n) len ≤
      cost (diff (spent n z) (spent n (retired (PortClip.append v op b) ds γ)))
        (PortResidual.tariff a c deg n)) :
    2242*physical n+522+whole a n ds.length (normalFee a n b) γ+
      (1024*physical n+J*physical n+price a.tab (FiveBound.width n) len)+1 ≤
      cost (diff (spent n z) (spent n v)) (PortResidual.tariff a c deg n) := by
  let ib := diff (spent n (retired (PortClip.append v op b) ds γ)) (spent n v)
  have receipt : PortRankLedger.Billed n v (retired (PortClip.append v op b) ds γ) ib := .inl rfl
  have pp := archiveFund a hn J hc deg one receipt
  have ext := (PortClip.composite v op ds b γ).1
  have combine := costCarry (spent n v) (spent n (retired (PortClip.append v op b) ds γ))
    (spent n z) (PortResidual.tariff a c deg n)
    (PortPrefix.progress hn old mid ext).1 (PortPrefix.progress hn mid now more).1
  dsimp only [ib] at pp
  rcases sweep with rfl|bound
  · unfold price
    simp only [Nat.zero_mul,Nat.zero_add]
    omega
  omega

#print axioms archiveFund
#print axioms archivePay

end PortCue
