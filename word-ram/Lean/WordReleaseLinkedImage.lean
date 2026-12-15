import WordReleaseFlags
import WordReleaseParking

namespace WordAudit.Schur
open WordRAM Native Ordinary ParityCode
open StencilPort (header)
open TensorBlocks (Table)
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

/-- One fixed suffix: open the ordinary release board, restore the saved
signed table by one structured instruction, then commit the release. -/
def linked (front tail:List Code) (t:Table) (restore:Code) :=
  finishFlagsCode (scratchFirst front t++[restore]) tail t

theorem flagsAppend (front tail:List Code) (t:Table) :
    finishFlagsCode front tail t =
      front++(FieldCPU.ChartNative.body (hitSense t) front.length++
        [Code.ordinary (.jump (rawExit front t))]++
        Alarm.TriggerBit.branch (rawExit front t+21+16)++
        commitFlags (rawExit front t+21)++tail) := by
  unfold finishFlagsCode splitFlagsFront beforeBranch
  simp only [List.append_assoc]

theorem linkedPieces (front tail:List Code) (t:Table) (restore:Code) :
    ∃ back, linked front tail t restore=(scratchFirst front t++[restore])++back ∧
      linked front tail t restore=scratchFirst front t++(restore::back) := by
  unfold linked
  rw [flagsAppend]
  refine ⟨_,rfl,?_⟩
  rw [List.append_assoc]
  rfl

theorem linkedRestore (front tail:List Code) (t:Table) (restore:Code) :
    (linked front tail t restore).getD (scratchFirst front t).length (.ordinary .abort)=restore := by
  obtain ⟨back,e,_⟩:=linkedPieces front tail t restore
  rw [e]
  exact WordBootCell.embedded (scratchFirst front t) [restore] back 0 (Nat.zero_lt_succ 0)

theorem linkedResume (front:List Code) (t:Table) (restore:Code) :
    (scratchFirst front t++[restore]).length=(scratchFirst front t).length+1 :=
  List.length_append ..

theorem linkedBound (front:List Code) (t:Table) (restore:Code) :
    (scratchFirst front t).length+1≤afterFlags (scratchFirst front t++[restore]) t := by
  rw [←linkedResume front t restore]
  unfold afterFlags rawExit
  omega

#print axioms linkedPieces
#print axioms linkedRestore
#print axioms linkedBound
end WordAudit.Schur
