import WordGaugePulseWidth
import WordClockRestartPlant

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

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P] {u : Input F P}


open StencilStartup (directory)
open WordRAM.FieldCPU (erase)
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {k:Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits)
    (resume stop : Nat) (back : List Code)

def fixedSeed :=
  let prog:=WordBootComputed.program a o resume stop back
  resume+stop+prog.length+Address.static (erase prog)+header a.tab+100000

def seedBound (u:Input F P) :=
  summaryBound a.tab (first a.tab) (top a o resume stop [] u) (physical u.n)+firstCost u+
    fixedSeed a o resume stop back+directory a.tab u.n+physical u.n*physical u.n

def launchRoom (u:Input F P) :=
  seedBound a o resume stop back u+WordRAM.Native.Pane.Restart.Plant.fee (physical u.n) (grand u)

def seedCoef :=
  WordBootComputedArm.coldCoefficient a o resume stop []+fixedSeed a o resume stop back+
    header a.tab+3000000

theorem launchCap (legal:u.Legal) :
    launchRoom a o resume stop back u ≤ seedCoef a o resume stop back*(u.n+2)^3:=by
  let T := a.tab
  let s := tail T (WordBootRosterAt.slot::back0 a o resume stop [])
  let A := baseCoeff T (pc0 T) (tailBasis T s)
  let C := extra a resume stop
  let pc := WordBootPrimeAt.next T (first T)
  let n := u.n+2
  let e := 3
  let V := n^e
  have pos : 1≤n := by unfold n; omega
  have V1 : 1≤V := Nat.one_le_pow _ _ pos
  have grow (j : Nat) (h : j≤e) : n^j≤V := Nat.pow_le_pow_right pos h
  have linear : n≤V := by simpa only [Nat.pow_one] using grow 1 (by unfold e; omega)
  have square : n*n≤V := by simpa only [Nat.pow_two] using grow 2 (by unfold e; omega)
  have cap : loadCap T (back0 a o resume stop []) u≤A*V :=
    Nat.le_trans (WordBootBasisBudget.capBound T (pc0 T) (tailBasis T s) legal)
      (Nat.mul_le_mul_left A (grow 3 (Nat.le_refl _)))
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
  have pcBound : pc+3000000*V≤C*V := by
    have h := Nat.mul_le_mul_right V pcFit
    rw [Nat.add_mul] at h
    have q : pc≤pc*V := Nat.le_mul_of_pos_right _ V1
    omega
  have main : summaryBound T (first T) (top a o resume stop [] u) (physical u.n)+firstCost u≤(A+C)*V := by
    unfold summaryBound
    change max (loadCap T (back0 a o resume stop []) u+55+fee u.n+1+cacheCost (physical u.n)) pc+
      firstCost u≤(A+C)*V
    have over : 3000000*V≤C*V := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul]
    omega
  have enf : A+C≤coeff T s+C := by unfold A coeff; omega

  have base:summaryBound T (first T) (top a o resume stop [] u) (physical u.n)+firstCost u
      ≤ WordBootComputedArm.coldCoefficient a o resume stop []*V:=
    main.trans (Nat.mul_le_mul_right _ enf)
  have fixed:=Nat.le_mul_of_pos_right (fixedSeed a o resume stop back) V1
  have hdr:=Nat.le_mul_of_pos_right (header a.tab) V1
  have up:u.n≤n:=by unfold n;omega
  have dim:u.n*u.n≤V:=(Nat.mul_le_mul up up).trans square
  have mass:physical u.n * physical u.n≤4096*V:=by
    rw [show physical u.n*physical u.n=4096*(u.n*u.n) by unfold physical;ring]
    exact Nat.mul_le_mul_left _ dim
  have line:physical u.n≤64*V:=Nat.mul_le_mul_left _ sz
  change (summaryBound T (first T) (top a o resume stop [] u) (physical u.n)+firstCost u+
      fixedSeed a o resume stop back+(header a.tab+8+3*physical u.n)+physical u.n*physical u.n)+
      (632*physical u.n+496+700000*(grand u*grand u)) ≤ seedCoef a o resume stop back*V
  unfold seedCoef
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
  omega

theorem seedReady (u:Input F P):
    let prog:=WordBootComputed.program a o resume stop back
    let b:=seedBound a o resume stop back u
    summaryBound a.tab (first a.tab) (top a o resume stop [] u) (physical u.n)+firstCost u ≤ b ∧
    top a o resume stop [] u ≤ b ∧ resume ≤ b ∧ Address.static (erase prog) ≤ b ∧
    prog.length ≤ b ∧ directory a.tab u.n+physical u.n*physical u.n ≤ b ∧ 100000 ≤ b:=by
  intro prog b
  unfold b seedBound fixedSeed summaryBound
  unfold prog
  dsimp only
  omega

#print axioms launchCap
#print axioms seedReady
end WordBootComputedBudget

