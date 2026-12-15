import WordFieldSchedule
import WordBootInvoiceTime

/-! Bound the ordinary part of the physical phase schedule separately
from its tensor-field part. Rates use the actual square-root blocking
dimensions, including the cached-comparison and miss costs. -/
namespace WordPhaseOrdinaryTariff
open Lean.Grind WordRAM WordRAM.Native ParityCode
open WordRAM.FieldCPU.Fine (ordinary missFee)
open WordRAM.FieldCPU (extras)
open WordAudit (blockCount blockWidth blockDims lane two_query_cost)
open FiveIndexCost (depth)
open PortController (grand)
open PortChart.Exit.RoundState.Rotor (Cursor)
open WordRelative.Source (Phase)
open WordOrbit (Invoice)

set_option maxRecDepth 8100
set_option maxHeartbeats 1800000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u}

theorem phase (legal : u.Legal) {ls : List (Invoice F P)} (ph : Phase c ls) :
    ordinary u (blockCount (grand u)) (blockWidth (grand u))*Native.slots ls+
      extras u ls*missFee u (blockCount (grand u)) (blockWidth (grand u)) ≤
    900000000*(grand u*grand u*blockWidth (grand u)*(depth (6*grand u)+1)) := by
  let G := grand u
  let w := blockWidth G
  let R := blockCount G
  let l := depth (6*G)+1
  let e := Native.slots ls
  have g1 : 1≤G := by unfold G grand;have := legal.1;omega
  obtain ⟨w1,rw,_,_⟩ := blockDims g1
  have le : e≤76*G := by
    have h := ph.bound
    unfold e Native.slots G
    omega
  have lo : 1≤l := by unfold l;omega
  have wr : R≤w := rw
  have unit : G≤G*w*l :=
    Nat.le_trans (Nat.le_mul_of_pos_right G w1) (Nat.le_mul_of_pos_right _ lo)
  have unit1 : 1≤G*w*l := Nat.le_trans g1 unit
  have gL : G*l≤G*w*l := Nat.mul_le_mul_right l (Nat.le_mul_of_pos_right G w1)
  have charge : Exact.charge R w≤1160*w := by unfold Exact.charge;omega
  have query : queryCost R w 2≤170*w := by rw [two_query_cost];omega
  have miss : missFee u R w≤75776*(w*l) := by
    have q := Nat.mul_le_mul (show 128*depth (6*G)≤128*l by unfold l;omega)
      (show 128+387*R+77*w≤592*w by omega)
    have eq : (128*l)*(592*w)=75776*(w*l) := by ring
    exact q.trans_eq eq
  have lanes : lane G R w≤1023*(G*w*l) := by
    have e₁ : (6*G*depth (6*G))*queryCost R w 2≤1020*(G*w*l) := by
      have q := Nat.mul_le_mul (Nat.mul_le_mul_left (6*G)
        (show depth (6*G)≤l by unfold l;omega)) query
      rwa [show 6*G*l*(170*w)=1020*(G*w*l) by ring] at q
    have e₂ : (depth (6*G)+2)*G≤3*(G*w*l) := by
      have q := Nat.mul_le_mul_right G (show depth (6*G)+2≤3*l by unfold l;omega)
      rw [show 3*l*G=3*(G*l) by ring] at q
      exact q.trans (Nat.mul_le_mul_left _ gL)
    exact (Nat.add_le_add e₁ e₂).trans_eq (by ring)
  have term : depth (6*G)*Exact.charge R w≤1160*(w*l) := by
    have q := Nat.mul_le_mul (show depth (6*G)≤l by unfold l;omega) charge
    rwa [show l*(1160*w)=1160*(w*l) by ring] at q
  have ordinary0 : ordinary u R w≤10200000*(G*w*l) := by
    have q := Nat.mul_le_mul_left (6*G) (Nat.add_le_add_right term 36)
    simp only [Nat.mul_add] at q
    rw [show 6*G*(1160*(w*l))=6960*(G*w*l) by ring] at q
    have p := Nat.mul_le_mul_left (128*G) miss
    rw [show 128*G*(75776*(w*l))=9699328*(G*w*l) by ring] at p
    have xl := Nat.mul_le_mul_left 384 lanes
    unfold ordinary
    change 6*G*(depth (6*G)*Exact.charge R w+36)+16+(186*G+12+384*lane G R w)+
      128*G*missFee u R w≤_
    rw [Nat.mul_add (6*G)]
    omega
  have a : ordinary u R w*e≤775200000*(G*G*w*l) := by
    have q := Nat.mul_le_mul ordinary0 le
    rwa [show 10200000*(G*w*l)*(76*G)=775200000*(G*G*w*l) by ring] at q
  have more : extras u ls≤1404*(G*G) := by
    have q := Nat.mul_le_mul_left (18*G) le
    rw [show 18*G*(76*G)=1368*(G*G) by ring] at q
    change 36*G^2+18*G*e≤_
    rw [Nat.pow_two]
    omega
  have b : extras u ls*missFee u R w≤106389504*(G*G*w*l) := by
    have q := Nat.mul_le_mul more miss
    rwa [show 1404*(G*G)*(75776*(w*l))=106389504*(G*G*w*l) by ring] at q
  change ordinary u R w*e+extras u ls*missFee u R w≤900000000*(G*G*w*l)
  omega

#print axioms phase
end WordPhaseOrdinaryTariff
