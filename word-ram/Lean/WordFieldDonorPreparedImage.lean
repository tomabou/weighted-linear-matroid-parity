import WordFieldDonorClassSetup
import WordFieldDonorArchiveActual

/-! The phase image has its actual price configuration and normalization
before the reusable cut-sweep blocks. No new code is generated between
cuts or computed based on a cut's number or its matrix entries. -/
namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind WordRAM Ordinary Native ParityCode
open RollKernel (Recipe)

set_option maxRecDepth 8400
set_option maxHeartbeats 1850000

def afterNormalize (t : TensorBlocks.Table) (front : List Code) (d : Nat) :=
  front++normalizeCode (StencilPort.header t) d

def withNormalize {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (d : Nat) (front inlet : List Code)
    (resume : Nat) (back : List Code) :=
  archiveImage a (afterNormalize a.tab front d++inlet) resume back

theorem normalizeLen (t : TensorBlocks.Table) (front : List Code) (d : Nat) :
    (afterNormalize t front d).length=front.length+22 := by
  unfold afterNormalize
  rw [List.length_append]
  rfl

theorem normalizeSuffix {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (d : Nat) (front inlet : List Code)
    (resume : Nat) (back : List Code) :
    ∃ tail,withNormalize a d front inlet resume back=
      front++normalizeCode (StencilPort.header a.tab) d++tail := by
  obtain ⟨tail,eq⟩:=beforeBody a (afterNormalize a.tab front d++inlet) resume back
  exact ⟨inlet++(retained resume++[.ordinary .abort]++tail),
    eq.trans (List.append_assoc ..)⟩

theorem inletPlacement {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (d : Nat) (front inlet : List Code)
    (resume : Nat) (back : List Code) :
    ∀ j<inlet.length,(withNormalize a d front inlet resume back).getD
      (front.length+22+j) (.ordinary .abort)=inlet.getD j (.ordinary .abort) := by
  obtain ⟨tail,eq⟩:=beforeBody a (afterNormalize a.tab front d++inlet) resume back
  have w : withNormalize a d front inlet resume back=
      afterNormalize a.tab front d++(inlet++(retained resume++[.ordinary .abort]++tail)) :=
    eq.trans (List.append_assoc ..)
  intro j hj
  rw [←normalizeLen a.tab front d,w]
  simp only [List.getD,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    List.getElem?_append_left hj]

#print axioms normalizeSuffix
#print axioms inletPlacement
end WordRAM.FieldCPU.DonorScan
