import WordReleaseLinkedImage
import WordReleaseBackupGlue

namespace WordAudit.Schur
open WordRAM Native Ordinary FieldCPU ParityCode
open WordAudit.Pairs
open WordRAM.Native.Low32.Chrono.Relay.Wing (enter)
open WordAudit.Pairs.Build (issueMatrix)
open TensorBlocks (Table)
set_option maxHeartbeats 2000000
set_option maxRecDepth 13500
set_option linter.unusedSectionVars false

/-- The release opener is an ordinary relocatable body. The prior image
supplies only its length to the compiler, never data or control pointers. -/
def openBody (t:Table) (p:Nat):List Code :=
  let lane:=p+1+19
  let peel:=lane+24
  let start:=peel+PeelMachine.size t PeelSolve.cmd+1
  let pre:=start+7
  [.execute false install] ++ issueMatrix (p+1) ++ Lane.scan lane ++
    Mating.place t peel start ++ Reply.code start ++ send pre ++
    ChartNative.body (sense t) (pre+24) ++
    [Code.ordinary (.jump (resumeAt t pre))] ++ finish 1 ++ Scratch.keepData ++ enter

theorem openBody_eq (t:Table) (f:List Code):
    scratchFirst f t=f++openBody t f.length := by
  let st:=stagedAt (inside f)
  let base:=f.length+1+19
  let lane:=base+24
  let op:=lane+PeelMachine.size t PeelSolve.cmd+1
  let pre:=op+7
  have insideLen:(inside f).length=f.length+1:=inside_length _
  have stageLen:st.length=base:=by unfold st base;rw [stagedAt_length,insideLen]
  have laneLen:(Lane.scanned st).length=lane:=by rw [Lane.width,stageLen]
  have replyLen:Reply.start st t=op:=by unfold Reply.start;rw [laneLen]
  have beforeLen:(prelude st t).length=pre:=by rw [prelude_length,replyLen]
  have sendLen:(send pre).length=24:=rfl
  have receiverTail : rest st [] t=
      send pre++ChartNative.body (sense t) (pre+24)++
      [Code.ordinary (.jump (resumeAt t pre))]++finish 1 := by
    simp only [rest,List.append_nil]
    rw [List.length_append,beforeLen,sendLen]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  have up : Lane.scanned st=((f++[.execute false install])++issueMatrix (f.length+1))++Lane.scan base := by
    unfold Lane.scanned
    rw [stageLen]
    unfold st stagedAt
    rw [insideLen]
    rfl
  unfold scratchFirst receiving
  change receiver st [] t++Scratch.keepData++enter=_
  rw [splice,receiverTail]
  unfold Reply.attach Mating.link
  rw [replyLen,laneLen,up]
  unfold openBody pre op lane base
  simp only [List.append_assoc]

def bodyAt (t:Table) (p:Nat):List Code :=
  let f:=List.replicate p (Code.ordinary .abort)
  (linked f [] t signedRestore).drop p

def bodyEnd (t:Table) (p:Nat):Nat:=p+(bodyAt t p).length

theorem flags_len (t:Table) {f g:List Code} (same:f.length=g.length) :
    afterFlags f t=afterFlags g t := by unfold afterFlags rawExit;rw [same]

theorem linkedSuffix (t:Table) (f tail:List Code):
    linked f tail t signedRestore=f++bodyAt t f.length++tail ∧
    afterFlags (scratchFirst f t++[signedRestore]) t=bodyEnd t f.length:=by
  let q:=f.length
  let d:=List.replicate q (Code.ordinary .abort)
  let sg (f:List Code):=scratchFirst f t++[signedRestore]
  have z:d.length=q:=List.length_replicate
  have eq : (sg d).length=(sg f).length:=by
    unfold sg
    rw [openBody_eq,openBody_eq]
    simp only [List.length_append,z]; rfl
  let chunk:=ChartNative.body (hitSense t) (sg f).length++
      [Code.ordinary (.jump (rawExit (sg f) t))]++
      Alarm.TriggerBit.branch (rawExit (sg f) t+21+16)++
      commitFlags (rawExit (sg f) t+21)
  let sub:=openBody t q++[signedRestore]++chunk
  have dBody:linked d [] t signedRestore=d++sub:=by
    unfold linked
    change finishFlagsCode (sg d) [] t=_
    rw [flagsAppend]
    simp only [rawExit,eq,List.append_nil]
    unfold sub chunk sg
    rw [openBody_eq,z]
    simp only [List.append_assoc,rawExit]
  have drop : bodyAt t q=sub:=by
    change (linked d [] t signedRestore).drop q=_
    rw [dBody,←z,List.drop_left]
  have fBody:linked f tail t signedRestore=f++sub++tail:=by
    unfold linked
    change finishFlagsCode (sg f) tail t=_
    rw [flagsAppend]
    unfold sub chunk sg
    rw [openBody_eq]
    simp only [List.append_assoc]; rfl
  refine ⟨fBody.trans (congrArg (fun r=>f++r++tail) drop.symm),?_⟩
  have fl := afterFlags_length (sg d) t
  have ee : linked d [] t signedRestore=finishFlagsCode (sg d) [] t:=rfl
  have c := (congrArg List.length dBody)
  rw [ee,fl,List.length_append,z,←drop] at c
  exact (flags_len t eq).symm.trans c

#print axioms openBody_eq
#print axioms linkedSuffix
end WordAudit.Schur
