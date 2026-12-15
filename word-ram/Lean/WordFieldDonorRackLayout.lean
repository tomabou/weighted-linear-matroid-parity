import WordFieldDonorRackImage
import WordFieldDonorGrandCtrl
import WordGaugeDeckContact

namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind WordRAM Ordinary Native RollKernel
open ContactPolish (rackCommand parkGrand recoverGrand)
open ChartNative (code)
open WordRAM.Native.Low32.Chrono.Tint
set_option maxRecDepth 8500
set_option maxHeartbeats 230000

def rackInput (front : List Code) := front++parkGrand

def rackExit {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (front : List Code) :=
  afterRack a (rackInput front)

def rackReady {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (front : List Code) :=
  let done:=rackExit a front
  done++recoverGrand done.length

def readyImage {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (d : Nat) (front back : List Code) (halt : Nat) :=
  Alumni.image a (Alumni.contactHead a.tab (rackReady a front) d) back halt

theorem readyLength {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (front : List Code) :
    (rackReady a front).length=(rackExit a front).length+8 := by
  unfold rackReady
  rw [List.length_append]
  rfl

theorem readySuffix {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (d : Nat)
    (front back : List Code) (halt : Nat) :
    ∃ tail,readyImage a d front back halt=rackReady a front++tail := by
  change ∃ _,Alumni.image a (deckHead a.tab (rackReady a front) d) back halt=_
  rw [normalDeckImage]
  obtain ⟨tail,eq⟩:=normalizeSuffix a d (rackReady a front)
    (Alumni.readyCode a.tab (afterNormalize a.tab (rackReady a front) d).length++
      Alumni.drive (deckHead a.tab (rackReady a front) d).length halt)
    (deckHead a.tab (rackReady a front) d).length back
  exact ⟨_,eq.trans (List.append_assoc ..)⟩

theorem readyRack {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (d : Nat)
    (front back : List Code) (halt : Nat) :
    ∃ tail,readyImage a d front back halt=code (rackCommand a) (rackInput front) (rackExit a front).length tail := by
  obtain ⟨tail,h⟩:=readySuffix a d front back halt
  rw [h]
  refine ⟨recoverGrand (rackExit a front).length++tail,?_⟩
  unfold rackReady rackExit
  simp [afterRack,ChartNative.body,code,PortChart.Cmd.length,Nat.add_assoc,List.append_assoc]

theorem readyPark {l b : Nat} (a : Recipe .rect (2*l) (4*l+1)) (d : Nat)
    (front back : List Code) (halt : Nat) (fit : Small b (front.length+1)) :
    Deck.Site (readyImage a d front back halt) b front.length parkGrand := by
  obtain ⟨tail,h⟩:=readyRack a d front back halt
  refine ⟨fit,?_⟩
  intro i hi
  change i<1 at hi
  have eq : readyImage a d front back halt=front++parkGrand++
      (ChartNative.body (rackCommand a) (rackInput front).length++
        .ordinary (.jump (rackExit a front).length)::tail) := by
    simpa only [code,rackInput,List.append_assoc] using h
  rw [eq]
  exact WordBootCell.embedded front parkGrand _ i hi

theorem readyRecover {l b : Nat} (a : Recipe .rect (2*l) (4*l+1)) (d : Nat)
    (front back : List Code) (halt : Nat) (fit : Small b ((rackExit a front).length+8)) :
    Deck.Site (readyImage a d front back halt) b (rackExit a front).length
      (recoverGrand (rackExit a front).length) := by
  obtain ⟨tail,eq⟩:=readySuffix a d front back halt
  rw [eq,rackReady,List.append_assoc]
  refine ⟨fit,?_⟩
  simpa only [List.append_assoc] using (WordBootCell.embedded (rackExit a front) (recoverGrand (rackExit a front).length) tail)

#print axioms readyRack
#print axioms readyPark
#print axioms readyRecover
end WordRAM.FieldCPU.DonorScan
