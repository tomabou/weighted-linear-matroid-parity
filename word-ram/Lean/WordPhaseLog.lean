import WordFieldSchedule
import WordBootInvoiceTime

namespace WordPhaseLog
set_option linter.unusedSectionVars false
open Lean.Grind WordRAM ParityCode
open ParityPriceDigits (count)
open PortController (grand)
open FiveIndexCost (depth)
open WordAudit (blockWidth)
open WordRelative.Source (Phase)
open WordOrbit (Invoice)
open WordRAM.FieldCPU (extras)
open WordRAM.FieldCPU.Fine (missFee ordinary)

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {c : PortChart.Exit.RoundState.Rotor.Cursor sc u}

theorem grand_ge (legal : u.Legal) : grand u≤2*u.n := by
  have l := legal.2.1
  unfold grand count Input.n at *
  omega

theorem depth_log (legal : u.Legal) : depth (6*grand u)+1≤9*logUnit u.n := by
  let n := u.n
  let G := grand u
  let l := logUnit n
  have n1 : 1≤n := Nat.le_trans legal.1 legal.2.1
  have g : G≤2*n := grand_ge legal
  have gp : 0<G := by have := legal.1; unfold G grand; omega
  have lim : n<2^l := by
    have m : n+2<2^l := (Nat.log2_lt (by omega)).mp (by unfold l logUnit;omega)
    omega
  have e : 2*(6*G)<2^(l+5) := by
    rw [Nat.pow_add]
    have f := Nat.mul_lt_mul_of_pos_left lim (show 0<24 by decide)
    change 2*(6*G)<2^l*32
    omega
  have pos : 2*(6*G)≠0 := by omega
  have b := (Nat.log2_lt pos).mpr e
  change (2*(6*G)).log2+2+1≤9*l
  have p : 1≤l := by unfold l logUnit;omega
  omega

theorem envelope (legal : u.Legal) {Gfee : Nat}
    (h : Gfee≤900000000*(grand u*grand u*blockWidth (grand u)*(depth (6*grand u)+1))) :
    Gfee≤32400000000*(u.n*u.n*blockWidth (grand u)*logUnit u.n) := by
  let G := grand u
  let n := u.n
  let w := blockWidth G
  let d := depth (6*G)+1
  let l := logUnit n
  have g : G*G≤4*(n*n) := by
    have s := Nat.mul_le_mul (grand_ge legal) (grand_ge legal)
    change G*G≤2*n*(2*n) at s
    rwa [show 2*n*(2*n)=4*(n*n) by ring] at s
  have p : d≤9*l := depth_log legal
  have a := Nat.mul_le_mul (Nat.mul_le_mul_right w g) p
  have eq : 900000000*(4*(n*n)*w*(9*l))=32400000000*(n*n*w*l) := by ring
  exact h.trans ((Nat.mul_le_mul_left _ a).trans_eq eq)

#print axioms envelope
end WordPhaseLog
