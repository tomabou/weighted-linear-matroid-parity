import WordFieldContactPivotRack
import WordFieldDonorRackLayout

namespace WordRAM.FieldCPU.ContactPeel
open WordRAM Ordinary Native RollKernel
open WordRAM.FieldCPU.DonorScan (rackInput deckHead afterNormalize normalizeCode normalizeSuffix normalDeckImage)
open ContactPolish (recoverGrand parkGrand rawRackCommand)
open WordRAM.Native.Low32.Chrono.Tint
set_option maxRecDepth 9200
set_option maxHeartbeats 300000

def exitPC {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (front : List Code) :=
  (beforeRack a (rackInput front)).length+(rawRackCommand a).size+1

def renewedRack {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (front : List Code) :=
  pivotRackImage a (rackInput front) [] (exitPC a front)

theorem renewedLen {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (front : List Code) :
    (renewedRack a front).length=exitPC a front := by
  simp [renewedRack,pivotRackImage,ChartNative.code,ChartNative.body,PortChart.Cmd.length,exitPC,Nat.add_assoc]

def renewedInput {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (front : List Code) :=
  renewedRack a front++recoverGrand (renewedRack a front).length

theorem renewedInputLen {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (front : List Code) :
    (renewedInput a front).length=(renewedRack a front).length+8 := by
  unfold renewedInput
  rw [List.length_append]
  rfl

def installedImage {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (d : Nat) (front back : List Code) (halt : Nat) :=
  Alumni.image a (Alumni.contactHead a.tab (renewedInput a front) d) back halt

theorem installedSuffix {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (d : Nat)
    (front back : List Code) (halt : Nat) :
    ∃ tail,installedImage a d front back halt=renewedInput a front++tail := by
  change ∃ _,Alumni.image a (deckHead a.tab (renewedInput a front) d) back halt=_
  rw [normalDeckImage]
  obtain ⟨tail,eq⟩:=normalizeSuffix a d (renewedInput a front)
    (Alumni.readyCode a.tab (afterNormalize a.tab (renewedInput a front) d).length++
      Alumni.drive (deckHead a.tab (renewedInput a front) d).length halt)
    (deckHead a.tab (renewedInput a front) d).length back
  exact ⟨_,eq.trans (List.append_assoc ..)⟩

theorem installedPivot {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (d : Nat)
    (front back : List Code) (halt : Nat) :
    ∃ tail,installedImage a d front back halt=
      pivotRackImage a (rackInput front) tail (renewedRack a front).length := by
  obtain ⟨tail,eq⟩:=installedSuffix a d front back halt
  refine ⟨recoverGrand (renewedRack a front).length++tail,?_⟩
  rw [eq,renewedInput,renewedLen]
  unfold renewedRack pivotRackImage ChartNative.code
  simp only [List.cons_append,List.nil_append,List.append_assoc]

theorem firstPrefix {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (front back : List Code) (ret : Nat) :
    ∃ tail,pivotRackImage a front back ret=front++tail := by
  have prefix0 : ∃ tail,afterBitmap a.tab front=front++tail :=
    ⟨place (PortBitmapCompact.cmd a.tab) front.length (front.length+StencilCode.size (PortBitmapCompact.cmd a.tab)+1),by simp only [afterBitmap,link,List.append_nil]⟩
  have prefix1 : ∃ tail,afterPeel a.tab front=front++tail := by
    obtain ⟨tail,eq⟩:=prefix0
    unfold afterPeel bitmapImage image
    rw [eq]
    simp only [List.append_assoc]
    exact ⟨_,rfl⟩
  have prefix2 : ∃ tail,beforeRack a front=front++tail := by
    obtain ⟨tail,eq⟩:=prefix1
    unfold beforeRack applyImage ChartNative.code
    rw [eq]
    simp only [List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨tail,eq⟩:=prefix2
  unfold pivotRackImage ChartNative.code
  rw [eq]
  simp only [List.append_assoc]
  exact ⟨_,rfl⟩

theorem installedPark {l b : Nat} (a : Recipe .rect (2*l) (4*l+1)) (d : Nat)
    (front back : List Code) (halt : Nat) (fit : Small b (front.length+1)) :
    DonorScan.Deck.Site (installedImage a d front back halt) b front.length parkGrand := by
  obtain ⟨tail,h⟩:=installedPivot a d front back halt
  obtain ⟨q,eq⟩:=firstPrefix a (rackInput front) tail (renewedRack a front).length
  refine ⟨fit,?_⟩
  rw [h,eq,rackInput]
  exact WordBootCell.embedded front parkGrand q

theorem installedRecover {l b : Nat} (a : Recipe .rect (2*l) (4*l+1)) (d : Nat)
    (front back : List Code) (halt : Nat) (fit : Small b ((renewedRack a front).length+8)) :
    DonorScan.Deck.Site (installedImage a d front back halt) b (renewedRack a front).length
      (recoverGrand (renewedRack a front).length) := by
  obtain ⟨tail,eq⟩:=installedSuffix a d front back halt
  rw [eq,renewedInput,List.append_assoc]
  refine ⟨fit,?_⟩
  simpa only [List.append_assoc] using
    (WordBootCell.embedded (renewedRack a front) (recoverGrand (renewedRack a front).length) tail)

#print axioms installedPivot
#print axioms installedPark
#print axioms installedRecover
end WordRAM.FieldCPU.ContactPeel
