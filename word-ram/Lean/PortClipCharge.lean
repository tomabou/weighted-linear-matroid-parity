import PortClipStep
import PortScanTariff
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The very same rank append used by the contraction pays the whole
physical marked-vector pass, update, actual rebuild and branch dispatch.
Source steps issue no rank, and are bounded by a fixed *linear* addition
to the neighboring scan, not by a fictitious matrix invoice. -/
namespace PortClipCharge
open Lean.Grind PortBill PortPrefix
open ParityCode
open PortClip (normalFee sourceFee append)
open PortRankLedger (Billed)
open FiveBound (width)
open FiveStoreBudget (credit adds)
open RollKernel (Recipe)
open TensorBlocks (Table)
open PhaseMachine (Bill)
variable {F P : Type} {n j k c : Nat} {bill : Bill} {o : FiveStore.Op F}

def minimum (a : Recipe .rect (2*k) (4*k+1)) :=
  StencilClipBuild.factor a.tab+StencilEdit.factor a.tab+530

theorem linear (hn : 0<n) : sourceFee n+1≤400*physical n := by
  unfold sourceFee PortRosterFuse.fee PortRoster.Stem.amount PortRoster.Stem.rank
    PortRoster.fee physical
  omega

theorem packet (hn : 0<n) (t : Table) :
    sourceFee n+1≤400*physical n*PortScanTariff.packet t n :=
  Nat.le_trans (linear hn) (Nat.le_mul_of_pos_right _ (by unfold PortScanTariff.packet;omega))

theorem pay (a : Recipe .rect (2*k) (4*k+1)) (hn : 0<n) (hc : minimum a≤c) (deg : Nat)
    (one : credit o=1) (h : bill.factors=credit o ∧ bill.rebuilds=j) :
    normalFee a n j+1≤cost bill (PortFuel.prices n c deg (StencilRepeat.fee a (physical n))) := by
  apply Nat.le_trans _ (PortRankLedger.cost_part h n _ c deg)
  have h1 : 1≤c := by unfold minimum at hc;omega
  have h2 : 256≤c := by unfold minimum at hc;omega
  have pos : 0<physical n := Nat.mul_pos (by decide : 0<64) hn
  have room := Nat.le_mul_of_pos_right (physical n) (FiveBound.width_pos hn)
  have src := linear hn
  unfold sourceFee at src
  have p := Nat.mul_le_mul_right (physical n*width n) hc
  have r := Nat.mul_le_mul_right (j*StencilRepeat.fee a (physical n)) h1
  have v := Nat.mul_le_mul_right (j*(physical n)^2) h2
  rw [minimum,Nat.add_mul,Nat.add_mul] at p
  rw [Nat.one_mul] at r
  rw [one,Nat.one_mul,normalFee,PortClip.cost,PortClip.amount,StencilEdit.fee,
    Nat.mul_add j,Nat.mul_left_comm j 256,Nat.mul_add j,Nat.mul_add c,Nat.mul_add c]
  omega

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P]
  {v : Book F P}

theorem due (h : Billed n v (append v o j) bill) :
    bill.factors=credit o ∧ bill.rebuilds=j := by
  rcases h with eq|eq <;> rw [eq] <;>
    change adds (v.log.edits++[o])-adds v.log.edits=credit o ∧ v.resets+j-v.resets=j <;>
    simp [adds]

theorem normalPay (a : Recipe .rect (2*k) (4*k+1)) (hn : 0<n)
    (hc : minimum a≤c) (deg : Nat) (one : credit o=1)
    (h : Billed n v (append v o j) bill) :
    normalFee a n j+1≤cost bill (PortFuel.prices n c deg (StencilRepeat.fee a (physical n))) :=
  pay a hn hc deg one (due h)

#print axioms linear
#print axioms packet
#print axioms pay
#print axioms due
#print axioms normalPay
end PortClipCharge
