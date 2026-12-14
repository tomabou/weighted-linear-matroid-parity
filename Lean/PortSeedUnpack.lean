import PortSeedMate
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Recover the logical donor and mate without random-access subtraction. -/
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

namespace Seed
open StencilPivotQueue (Pairs words)
variable {xs : Pairs} {P₀ b d r : Nat}


def difference (d r : Nat) :=
  block [.mov d 27,.lit (d+1) 0] ;;ₚ
  loop (.le r d) (block [.inc d,.inc (d+1)])
def unpack := difference 13 17 ;;ₚ difference 15 18

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem differenceRun (sc : Scalars P) (u : Input F P) (lt : d+1<r)
    (pm : x.index 27=M) (pr : x.index r=M+i) :
    ∃ y, Runs sc u (difference d r) x y (4*i+3) ∧ Untouched x y d (d+1) ∧ y.index (d+1)=i := by
  let a := after sc x [.mov d 27,.lit (d+1) 0]
  let I (v : Nat) (y : Ctrl F P) := Untouched x y d (d+1) ∧ y.index d=M+v ∧ y.index (d+1)=v
  have start : I 0 a := by
    refine ⟨⟨?_,rfl,rfl,rfl⟩,?_,?_⟩
    · intro k h
      simp only [a,after,act]
      repeat rw [set_ne _ _ (by omega)]
    · simp only [a,after,act]
      rw [set_ne _ _ (by omega),set_eq,pm,Nat.add_zero]
    · exact set_eq _ _ _
  have step (v : Nat) (hv : v<i) (y : Ctrl F P) (h : I v y) :
      ¬test y (.le r d) ∧ ∃ z, Runs sc u (block [.inc d,.inc (d+1)]) y z 2 ∧ I (v+1) z := by
    refine ⟨?_,_,straight sc u y [.inc d,.inc (d+1)],⟨?_,h.1.field,h.1.val,h.1.res⟩,?_,?_⟩
    · rw [test,h.1.same _ (by omega),pr,h.2.1];omega
    · intro k hk
      simp only [after,act]
      repeat rw [set_ne _ _ (by omega)]
      exact h.1.same _ hk
    · simp only [after,act]
      rw [set_ne _ _ (by omega),set_eq,h.2.1,Nat.add_assoc]
    · simp only [after,act]
      rw [set_eq,set_ne _ _ (by omega),h.2.2]
  have stop (y : Ctrl F P) (h : I i y) : test y (.le r d) := by
    rw [test,h.1.same _ (by omega),pr,h.2.1]
    exact Nat.le_refl _
  obtain ⟨y,e,h⟩ := iterate I start step stop
  refine ⟨y,((straight sc u x [.mov d 27,.lit (d+1) 0]).seq e).mono ?_,h.1,h.2.2⟩
  change 2+(i*(2+2)+1)≤_
  omega

theorem unpackRun (sc : Scalars P) (u : Input F P) (pm : x.index 27=M) (h : hit M i j x) :
    ∃ y, Runs sc u unpack x y (4*i+4*j+6) ∧ Untouched x y 13 16 ∧
      y.index 14=i ∧ y.index 16=j := by
  obtain ⟨z,e,a,f⟩ := differenceRun sc u (d:=13) (r:=17) (by decide) pm h.1
  obtain ⟨y,g,b,k⟩ := differenceRun sc u (d:=15) (r:=18) (x:=z) (by decide)
    ((a.same _ (by decide)).trans pm) ((a.same _ (by decide)).trans h.2)
  exact ⟨y,(e.seq g).mono (by omega),⟨fun _ l=>(b.same _ (by omega)).trans
    (a.same _ (by omega)),b.field.trans a.field,b.val.trans a.val,b.res.trans a.res⟩,
    (b.same _ (by decide)).trans f,k⟩

#print axioms differenceRun
#print axioms unpackRun
end Seed
end PortTwin
