import PortArmPress

/-! The linear DFS/packing overhead is paid out of the genuine creation
rank on this fold, not out of a possibly empty cue list. The grouped
sweep itself consumes the actual per-target ledger debit. -/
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

def minimum (a : Recipe .rect (2*k) (4*k+1)) :=
  max (PortArmPay.minimum a+4096) (StencilShearLoop.factor a.tab)

theorem fundedPress (a : Recipe .rect (2*k) (4*k+1)) (hn : 0<n)
    (hc : minimum a≤c) (deg : Nat) (one : credit op=1)
    (receipt : PortRankLedger.Billed n v (retired (PortClip.append v op b) ds γ) bill) :
    1084*physical n+212+whole a n ds.length (normalFee a n b) γ+
      2048*physical n+2 ≤ cost bill (PortResidual.tariff a c deg n) := by
  let c₀ := PortArmPay.minimum a
  let charge := physical n*FiveBound.width n+
    b*((physical n)^2+StencilRepeat.fee a (physical n))
  have enough : c₀+4096≤c := Nat.le_trans (Nat.le_max_left _ _) hc
  have c0 : c₀≤c := by omega
  have lo := Nat.le_mul_of_pos_right (physical n) (FiveBound.width_pos hn)
  have m : 64≤physical n := by unfold physical;omega
  have add : 1084*physical n+212+2048*physical n+1≤4096*charge := by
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

theorem costCarry (a b c r : Bill) (ab : a.LE b) (bc : b.LE c) :
    cost (diff b a) r+cost (diff c b) r≤cost (diff c a) r := by
  have e := PortPrefix.carry ab bc
  obtain ⟨s,f,t,i⟩ := e
  simp only [cost,Bill.price,Bill.add,Nat.add_mul] at *
  have a := Nat.mul_le_mul_right r.scan s
  have b := Nat.mul_le_mul_right r.factors f
  have c := Nat.mul_le_mul_right r.rebuilds t
  have d := Nat.mul_le_mul_right r.index i
  simp only [Nat.add_mul] at a b c d
  omega

theorem bothPay (a : Recipe .rect (2*k) (4*k+1)) (hn : 0<n)
    (hc : minimum a≤c) (deg : Nat) (one : credit op=1)
    (old : Certified u.m n v)
    (mid : Certified u.m n (retired (PortClip.append v op b) ds γ))
    (now : Certified u.m n z)
    (more : Extends (retired (PortClip.append v op b) ds γ) z)
    (len : Nat)
    (sweep : len=0 ∨ price a.tab (FiveBound.width n) len ≤
      cost (diff (spent n z) (spent n (retired (PortClip.append v op b) ds γ)))
        (PortResidual.tariff a c deg n)) :
    1084*physical n+212+whole a n ds.length (normalFee a n b) γ+
      (2048*physical n+price a.tab (FiveBound.width n) len)+1 ≤
      cost (diff (spent n z) (spent n v)) (PortResidual.tariff a c deg n) := by
  let ib := diff (spent n (retired (PortClip.append v op b) ds γ)) (spent n v)
  have receipt : PortRankLedger.Billed n v (retired (PortClip.append v op b) ds γ) ib := .inl rfl
  have pp := fundedPress a hn hc deg one receipt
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

#print axioms fundedPress
#print axioms bothPay
end PortCue
