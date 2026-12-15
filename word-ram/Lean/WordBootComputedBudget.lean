import WordBootComputed
import WordBootGenericArm
import WordBootExtendedBudget

namespace WordBootComputedBudget
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordRAM.FieldCPU.Portal.Loop (signals board)
open WordRAM.FieldCPU.Joined (Exits)
open WordRAM.FieldCPU.Seal (fee)
open WordAudit.Foreign.Weave (cacheCost firstCost pinCost once openingCost budget addressPrice)
open WordBootComputed (first prelude remains)
open WordBootBoardAt (summaryBound)
open WordBootSealRoster (loadCap)
open WordBootSealLink (tail)
open WordBootBasisBudget (baseCoeff)
open WordBootWarmBudget (coeff tailBasis)
open WordBootFullWarm (pc0)
open PortController (grand)
open PortBill (physical)
open StencilPort (header)
open RollKernel (Recipe)

def lines {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (resume : Nat) :=
  (signals a.tab (board a.tab (prelude a.tab) resume)).length+144

def extra {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (resume stop : Nat) :=
  (WordBootPrimeAt.next a.tab (first a.tab)) + lines a resume + resume+stop+header a.tab+5+4000000

def back0 {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits)
    (resume stop : Nat) (back : List Code) :=
  WordBootPrimeAt.text a.tab (first a.tab)++remains a o resume stop back

def top {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits)
    (resume stop : Nat) (back : List Code) (u : Input F P) :=
  loadCap a.tab (back0 a o resume stop back) u+55+fee u.n+1

def bits {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits)
    (resume stop : Nat) (back : List Code) (d n : Nat) :=
  logWords (coeff a.tab (tail a.tab (WordBootRosterAt.slot::back0 a o resume stop back))+extra a resume stop)
    (max 3 (d+1)) n

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P] {u : Input F P}

theorem room {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits)
    (resume stop : Nat) (back : List Code) (d : Nat) (legal : u.Legal) :
    let b := bits a o resume stop back d u.n
    Small b (summaryBound a.tab (first a.tab) (top a o resume stop back u) (physical u.n)+firstCost u) ∧
    Small b (lines a resume) ∧ Small b resume ∧ Small b stop ∧ Small b (header a.tab+5) := by
  let T := a.tab
  let s := tail T (WordBootRosterAt.slot::back0 a o resume stop back)
  let A := baseCoeff T (pc0 T) (tailBasis T s)
  let C := extra a resume stop
  let pc := WordBootPrimeAt.next T (first T)
  let n := u.n+2
  let e := max 3 (d+1)
  let V := n^e
  have pos : 1≤n := by unfold n; omega
  have V1 : 1≤V := Nat.one_le_pow _ _ pos
  have grow (j : Nat) (h : j≤e) : n^j≤V := Nat.pow_le_pow_right pos h
  have linear : n≤V := by simpa only [Nat.pow_one] using grow 1 (by unfold e; omega)
  have square : n*n≤V := by simpa only [Nat.pow_two] using grow 2 (by unfold e; omega)
  have cap : loadCap T (back0 a o resume stop back) u≤A*V :=
    Nat.le_trans (WordBootBasisBudget.capBound T (pc0 T) (tailBasis T s) legal)
      (Nat.mul_le_mul_left A (grow 3 (Nat.le_max_left _ _)))
  have g : grand u≤2*n := by
    have h := legal.2.1
    unfold grand ParityPriceDigits.count n Input.n at *
    omega
  have gg : (grand u)*(grand u)≤4*V := by
    have r := Nat.mul_le_mul g g
    rw [show 2*n*(2*n)=4*(n*n) by ring] at r
    exact Nat.le_trans r (Nat.mul_le_mul_left _ square)
  have sz : u.n≤V := by unfold n at linear; omega
  have service : firstCost u≤2900000*V := by
    unfold firstCost pinCost once openingCost budget addressPrice physical
    omega
  have simpler : fee u.n+55+1+cacheCost (physical u.n)≤30000*V := by
    unfold fee cacheCost physical
    omega
  have pcFit : pc+3000000≤C := by unfold pc C extra T; omega
  have growC {j : Nat} (h : j≤C) : j≤C*V := Nat.le_trans h (Nat.le_mul_of_pos_right _ V1)
  have pcBound : pc+3000000*V≤C*V := by
    have h := Nat.mul_le_mul_right V pcFit
    rw [Nat.add_mul] at h
    have q : pc≤pc*V := Nat.le_mul_of_pos_right _ V1
    omega
  have main : summaryBound T (first T) (top a o resume stop back u) (physical u.n)+firstCost u≤(A+C)*V := by
    unfold summaryBound
    change max (loadCap T (back0 a o resume stop back) u+55+fee u.n+1+cacheCost (physical u.n)) pc+
      firstCost u≤(A+C)*V
    have over : 3000000*V≤C*V := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul]
    omega
  have enf : A+C≤coeff T s+C := by unfold A coeff; omega
  have room' {j : Nat} (h : j≤(A+C)*V) : Small (bits a o resume stop back d u.n) j :=
    logWords_room _ _ _ _ (Nat.le_trans h (Nat.mul_le_mul_right V enf))
  have plain {j : Nat} (h : j≤C) : Small (bits a o resume stop back d u.n) j :=
    room' (Nat.le_trans (growC h) (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
  exact ⟨room' main,plain (by unfold C extra;omega),plain (by unfold C extra;omega),
    plain (by unfold C extra;omega),plain (by unfold C extra;omega)⟩

#print axioms room
end WordBootComputedBudget
