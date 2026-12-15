import WordCPUMarkedBound
import WordLapseMarkedNative
import WordAuditBindDry

namespace WordAudit.Clock.Agenda.Send.High.Grid
open Lean.Grind WordRAM Ordinary Native ParityCode
open RollKernel (Recipe)
open WordAudit.Sweep
open WordBootComputedBudget (launchRoom seedReady launchCap)
open Native.Flow (Dry Good)
open FieldCPU.Repair.Reseat (At)
open StencilPort (header)
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000
set_option linter.unusedSectionVars false

variable {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (d : Nat)

/-- Fixed branch compiled before the field and input are given. -/
def releaseArm := Lapse.markedAt a (Lapse.fastAt (header a.tab))

theorem releaseArm_dry (p pc : Nat) : Dry (releaseArm a p pc) :=
  Lapse.markedDry a _ (Native.Flow.Dry.primerStamped _) p pc

theorem releaseArm_shape (p pc : Nat) :
    (releaseArm a p pc).length=(releaseArm a p 0).length :=
  Lapse.fixedMarked a _ p pc

theorem releaseArm_receipt
    (exclude : ∀ {b p pc : Nat},
      let c:=stationed a (loadedSeed a (wordDesign d)) (releaseArm a)
      Small b (binary a c).length →
      At p (Lapse.settle a p pc) (binary a c) →
      ∃zone:Nat→Prop, Good b zone 0 (binary a c) ∧ ¬zone p) :
    HasMarked a d := by
  let marked:=releaseArm a
  let g:=wordDesign d
  let A₀:=Lapse.rate a Lapse.factor
  let sweep:=Seed.sectionAt a.tab
  let sched:=Bind.mountedAt a.tab
  let post:=quietPost marked
  let pad:=wordPad a g sweep sched post A₀
  let back:=coldTail a g sweep sched post
  have shape:=releaseArm_shape a
  refine ⟨g,marked,A₀,rfl,shape,?_⟩
  intro F f eq finite m cols M w bounds p u b C I W legal _even _big
  have ints : WordSize.Axis.Integers rational u W := fun i hi =>
    ⟨w i,integerWeights m cols M w i hi,bounds i hi⟩
  have down (z:Nat) (l:z≤pad) : Small pad z :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) l)
  have base : Small pad 5000 := down 5000 ((Nat.le_succ 5000).trans (le_max_left _ _))
  have lift : WordGlobalWidth.bits pad g.d u.n≤b :=
    roomLift a g sweep sched post A₀ u.n
  have code : binary a p = WordBootComputed.program a g.ex (coldPC a g) g.halt back :=
    cold_end a g sweep sched post (fixedBranch a (loadedSeed a g) shape)
  have numbers := seedReady a g.ex (coldPC a g) g.halt back u
  have capA : Small b (readyRoom a g sweep sched post u) := by
    have h := WordBootComputedArm.pairedWater a g.ex (coldPC a g) g.halt back g.d A₀
      (binary a p).length (rank:=u.m) (debt:=0) legal.2.1
      (launchCap a g.ex (coldPC a g) g.halt back legal) (by decide : 3≤12) (le_max_right 5001 _)
    exact h.down ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have size : Small b (binary a p).length := by
    apply capA.down
    unfold readyRoom launchRoom
    rw [code]
    exact numbers.2.2.2.2.1.trans (Nat.le_add_right _ _)
  exact Lapse.markedNative legal ints (Nat.le_refl _) base lift (fun _ loc => exclude size loc)

#print axioms releaseArm_receipt
end WordAudit.Clock.Agenda.Send.High.Grid

