import WordGaugeBitmapLink

namespace WordRAM.FieldCPU.ContactSeed.Returning
open Lean.Grind WordRAM WordRAM.Native Ordinary RollKernel ParityCode ParityRectRun
open WordBootAuxCPU (jumpAt)
set_option maxHeartbeats 1000000
set_option maxRecDepth 9300
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] {b f l : Nat}
  {C : Codec F f} {I : InputROM b f} {X : Ctrl F P} {H : File b}

def resumeCode (dest : Nat) : List Code := [.ordinary (.jump dest)]

/-- At the end of the history restoration there is a literal jump to the
same reusable exploration entry, nondependent on the solved contact. -/
theorem resumeSlot (a : Recipe .rect (2*l) (4*l+1)) (d : Nat)
    (base back : List Code) (dest : Nat) :
    (ramp a d base (resumeCode dest) back).getD (base.length+3) (.ordinary .abort)
      = .ordinary (.jump dest) := by
  let right:=resumeCode dest
  let left:=stepIn base right
  let stage:=stair a.tab left right
  let front:=left++WordRAM.Native.Low32.Chrono.Tint.Return.Inactive.program a.tab
  obtain ⟨tail,eq⟩:=frontAt a d stage back left.length
  have len:front.length=base.length+3:=by
    unfold front
    rw [List.length_append,stepLength]
    have e:(WordRAM.Native.Low32.Chrono.Tint.Return.Inactive.program a.tab).length=2:=rfl
    rw [e]
  have same : stage=front++right:=by unfold stage stair front; rfl
  change (built a d stage back left.length).getD (base.length+3) (.ordinary .abort)=_
  rw [eq,same,←len]
  have slot:=WordBootCell.embedded front right (frame a.tab stage.length left.length++tail) 0
    (show 0<right.length from by simp [right,resumeCode])
  simpa only [List.append_assoc,Nat.add_zero,List.getD_cons_zero,same,right,resumeCode] using slot

theorem resumeOnce (a : Recipe .rect (2*l) (4*l+1)) (d : Nat)
    (base back : List Code) (dest : Nat) (fit : Small b (base.length+3)) :
    Run C I (ramp a d base (resumeCode dest) back)
      (state C H (jump X (base.length+3))) (.step (state C H (jump X dest))) 1 :=
  .one (jumpAt (C:=C) (I:=I) (σ:=lower b C X) (H:=H) fit (resumeSlot a d base back dest))

#print axioms resumeOnce
end WordRAM.FieldCPU.ContactSeed.Returning
