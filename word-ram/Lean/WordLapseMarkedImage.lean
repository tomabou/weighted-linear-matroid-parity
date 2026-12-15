import WordReleaseSuffix
import WordReleaseLinkedDry
import WordAfterCutSettleDry

namespace WordAudit.Schur
open WordRAM Native Ordinary FieldCPU ParityCode
open WordAudit.Pairs
open TensorBlocks (Table)
set_option maxRecDepth 14500
set_option maxHeartbeats 1700000

/-- The absolute start of the release does not change its width. -/
theorem bodySpan (t : Table) (p : Nat) :
    (bodyAt t p).length =
      PeelMachine.size t PeelSolve.cmd + (sense t).size + (hitSense t).size + 168 := by
  have h := (linkedSuffix t (List.replicate p (Code.ordinary .abort)) []).2
  simp only [afterFlags, rawExit, List.length_append, List.length_cons, List.length_nil,
    scratchLength, receivedLength, endAt, resumeAt, prelude_length, Reply.start,
    Lane.width, stagedAt_length, inside_length, List.length_replicate, bodyEnd] at h
  omega

end WordAudit.Schur

namespace WordAudit.Clock.Agenda.Send.High.Lapse
open WordRAM Native Ordinary FieldCPU
open RollKernel (Recipe)
open Repair.Reseat (At)
open WordAudit.Schur (bodyAt bodyEnd linked signedRestore scratchFirst afterFlags linkedSuffix)
open WordRAM.Native.Flow (Dry Ext nilDry)
set_option maxRecDepth 14500
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false

variable {k:Nat} (a:Recipe .rect (2*k) (4*k+1))
  (fastCode:Nat→List Code)

def flagEntry (p:Nat):Nat:=p+(fastCode p).length
def markExit (p:Nat):Nat:=bodyEnd a.tab (flagEntry fastCode p)

/-- The literal marked image has one Fast section, one open/commit section,
and the final post-release field/index section. Position numbers are known
to the compiler, and no prefix contents enter the release code. -/
def markedAt (p pc:Nat):List Code:=
  fastCode p++bodyAt a.tab (flagEntry fastCode p)++settle a (markExit a fastCode p) pc

theorem markedLength (p pc:Nat):(markedAt a fastCode p pc).length =
    (fastCode p).length+(bodyAt a.tab (flagEntry fastCode p)).length+settleLen a := by
  unfold markedAt
  simp only [List.length_append,settleSpan]

theorem fixedMarked (p pc:Nat):(markedAt a fastCode p pc).length=(markedAt a fastCode p 0).length:=by
  rw [markedLength,markedLength]

theorem relocatedMarked {p q pc qc:Nat} (len : (fastCode p).length = (fastCode q).length) :
    (markedAt a fastCode p pc).length = (markedAt a fastCode q qc).length := by
  rw [markedLength,markedLength,WordAudit.Schur.bodySpan,WordAudit.Schur.bodySpan,len]

theorem markedWindow (p pc:Nat) :
    p≤markExit a fastCode p ∧ markExit a fastCode p≤p+(markedAt a fastCode p pc).length := by
  rw [markedLength]
  unfold markExit flagEntry bodyEnd
  omega

theorem markedDry (all:∀p,Dry (fastCode p)) (p pc:Nat):Dry (markedAt a fastCode p pc) := by
  have f:Dry (bodyAt a.tab (flagEntry fastCode p)) := by
    let front := List.replicate (flagEntry fastCode p) (Code.ordinary .abort)
    obtain ⟨mid, eq, dry⟩ := Ext.linkedRelease front [] a.tab signedRestore rfl nilDry
    have len : front.length = flagEntry fastCode p := List.length_replicate
    change Dry ((linked front [] a.tab signedRestore).drop (flagEntry fastCode p))
    rw [eq, ←len, List.drop_left]
    exact dry
  exact ((all p).cat f).cat (settleDry a _ _)

theorem markedImage {prog:List Code} {p pc:Nat}
    (site:At p (markedAt a fastCode p pc) prog):
    ∃ f tail : List Code, f.length=flagEntry fastCode p ∧
      prog=linked f (settle a (markExit a fastCode p) pc++tail) a.tab signedRestore ∧
      afterFlags (scratchFirst f a.tab++[signedRestore]) a.tab=markExit a fastCode p ∧
      At p (fastCode p) prog ∧ At (markExit a fastCode p) (settle a (markExit a fastCode p) pc) prog := by
  obtain ⟨front,tail,entry,image⟩:=site
  let f:=front++fastCode p
  have length:f.length=flagEntry fastCode p:=by
    unfold f flagEntry
    rw [List.length_append,←entry]
  let middle:=bodyAt a.tab (flagEntry fastCode p)
  let replay:=settle a (markExit a fastCode p) pc
  have img : prog=f++middle++replay++tail:=by
    unfold f middle replay
    rw [image]
    unfold markedAt
    simp only [List.append_assoc]
  have after : (f++middle).length=markExit a fastCode p:=by
    unfold middle markExit bodyEnd
    rw [List.length_append,length]
  obtain ⟨chain,done⟩:=linkedSuffix a.tab f (replay++tail)
  rw [length] at chain done
  refine ⟨f,tail,length,?_,done,⟨front,middle++(replay++tail),entry,?_⟩,
    ⟨f++middle,tail,after.symm,img.trans (List.append_assoc ..)⟩⟩
  · change prog=linked f (replay++tail) a.tab signedRestore
    rw [chain,img]
    simp only [middle,List.append_assoc]
  rw [img]
  unfold f
  simp only [List.append_assoc]

#print axioms markedImage
#print axioms markedDry
end WordAudit.Clock.Agenda.Send.High.Lapse
