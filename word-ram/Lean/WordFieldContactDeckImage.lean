import WordFieldContactDeckRun
import WordFieldContactCopyReturn
namespace WordRAM.FieldCPU.ContactSeed.CardWords
open Lean.Grind WordRAM Native Ordinary ParityCode ParityRectRun
open WordRAM.Native.Low32.Chrono.Tint
open WordRAM.Native.Low32.Chrono.Tint.Alumni (src)
open WordRAM.Native.Low32.Chrono.Tint.Archive (count)
open WordRAM.FieldCPU.DonorScan.Deck.Bits (loader loaderLength)
open WordBootAuxCPU (atPC)
open WordBootGate (save ownEnv sameEnv)
open WordRelative.Source (Reach contactAt)
open PortChart.Exit
open PortChart.Exit.RoundState.Rotor (Cursor)
open PortBill (physical)
open PortClip (Live)
open StencilPort (header)
open StencilStartup (directory)
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
set_option linter.unusedSectionVars false

def beforeDeck (t : TensorBlocks.Table) (front : List Code) :=
  front++CopyMap.close (header t)++[.compute false .seen (.reg .hit)]
def afterDeck (t : TensorBlocks.Table) (front back : List Code) :=
  loopImage (beforeDeck t front) ([.compute false .hit (.reg .seen)]++back) maskE

def deckFront (t : TensorBlocks.Table) (front : List Code) := afterDeck t front []

def deckSuffix (t : TensorBlocks.Table) (front : List Code) : List Code :=
  (deckFront t front).drop front.length

theorem deckSuffixEq (t : TensorBlocks.Table) (front : List Code) :
    deckFront t front=front++deckSuffix t front := by
  unfold deckSuffix
  suffices ∃ suffix,deckFront t front=front++suffix by
    obtain ⟨suffix,eq⟩:=this
    rw [eq]
    simp
  simp only [deckFront,afterDeck,loopImage,cardImage,afterCard,ChartNative.code,
    fieldsFront,stub,beforeDeck,List.append_assoc,List.cons_append,List.nil_append]
  exact ⟨_,rfl⟩

theorem deckFrontLen (t : TensorBlocks.Table) (front : List Code) :
    (deckFront t front).length=loopAfter (beforeDeck t front)+1 := by
  simp [deckFront,afterDeck,loopImage,cardImage,headLen,loaderLength,loopAfter,Nat.add_assoc]

theorem afterDeckEq (t : TensorBlocks.Table) (front back : List Code) :
    afterDeck t front back=deckFront t front++back := by
  simp only [afterDeck,deckFront,loopImage,cardImage,List.append_assoc,List.cons_append,List.nil_append]

theorem beforeDeckLen (t : TensorBlocks.Table) (front : List Code) :
    (beforeDeck t front).length=front.length+4 := by simp [beforeDeck,CopyMap.close]

theorem beforeStub (t : TensorBlocks.Table) (front back : List Code) :
    ∃tail,afterDeck t front back=beforeDeck t front++tail := by
  unfold afterDeck loopImage cardImage afterCard ChartNative.code fieldsFront stub
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  exact ⟨_,rfl⟩

theorem fullLog (t : TensorBlocks.Table) (front back : List Code) :
    (afterDeck t front back).getD (loopAfter (beforeDeck t front)) (.ordinary .abort)=
      .compute false .hit (.reg .seen) := by
  let light:=afterCard (stub (beforeDeck t front))++loader maskE (headPC (stub (beforeDeck t front)))++
    [Code.ordinary (.jump (beforeDeck t front).length)]
  have ln : light.length=loopAfter (beforeDeck t front) := by
    simp [light,headLen,loaderLength,loopAfter]
  have srcEq : afterDeck t front back=light++[Code.compute false .hit (.reg .seen)]++back := by
    simp only [light,afterDeck,loopImage,cardImage,List.append_assoc,List.cons_append,List.nil_append]
  rw [srcEq,←ln]
  exact WordBootCell.embedded light [Code.compute false .hit (.reg .seen)] back 0 (show 0<1 by decide)


#print axioms deckSuffixEq
#print axioms fullLog
end WordRAM.FieldCPU.ContactSeed.CardWords
