import WordBootArmedTariff
import WordBootLedger

/-! Transfer physical word-operation invoices to a common exponent. The
sqrt term is taken at the padded ground size, not the original n. -/
namespace WordBootScaleTime
open WordRAM
open WordRAM.WordTime
open Lean.Grind ParityCode
open WordAudit (blockWidth blockDims)
open PortController (grand)
open ParityPriceDigits (count)

theorem padded {F P : Type} [Lean.Grind.Field F] [DecidableEq F] {u : Input F P} (legal : u.Legal) :
    blockWidth (grand u)*blockWidth (grand u)≤8*u.n := by
  have m := legal.1
  have n := legal.2.1
  have g : 1≤grand u := by unfold grand; omega
  have d : grand u≤2*u.n := by unfold grand count Input.n at *; omega
  exact Nat.le_trans (blockDims g).2.2.2 (by omega)

theorem padded_lane {F P : Type} [Lean.Grind.Field F] [DecidableEq F] {u : Input F P} (legal : u.Legal) :
    blockWidth (grand u)≤3*blockWidth u.n := by
  have h := padded legal
  let a := blockWidth (grand u)
  let b := blockWidth u.n
  have sq : u.n<b*b := Nat.lt_succ_sqrt u.n
  by_contra! lt
  have big := Nat.mul_le_mul (Nat.le_of_lt lt) (Nat.le_of_lt lt)
  rw [show 3*b*(3*b)=9*(b*b) by ring] at big
  change a*a≤8*u.n at h
  change 9*(b*b)≤a*a at big
  omega

theorem bill {F P : Type} [Lean.Grind.Field F] [DecidableEq F] {u : Input F P} {t C d k : Nat} (legal : u.Legal) (pos : 0<k)
    (h : t≤C*u.m*u.n*u.n*blockWidth (grand u)*(logUnit u.n)^d) :
    t^(2*k)≤(coefficient (3*C) d k*u.m)^(2*k)*u.n^(5*k+1) := by
  have n : 1≤u.n:=Nat.le_trans legal.1 legal.2.1
  have step := Nat.mul_le_mul_right ((logUnit u.n)^d)
    (Nat.mul_le_mul_left (C*u.m*u.n*u.n) (padded_lane legal))
  have pay : t≤3*C*u.m*u.n*u.n*blockWidth u.n*(logUnit u.n)^d := by
    apply Nat.le_trans h
    convert step using 1
    ring
  exact envelope pos n (blockDims n).2.2.2 pay

#print axioms bill
end WordBootScaleTime
