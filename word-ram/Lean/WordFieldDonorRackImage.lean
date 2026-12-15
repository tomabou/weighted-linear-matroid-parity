import WordFieldDonorRackCode
import WordFieldDonorNormalizedDeck

/-! One fixed join site from the field-reindexing code to price
normalization. The target is the adjacent instruction, independent of
the contact and of the input. -/
namespace WordRAM.FieldCPU.DonorScan
open WordRAM Native Ordinary RollKernel
open ContactPolish (rackCommand)
open ChartNative (body code)

def afterRack {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (front : List Code) :=
  code (rackCommand a) front (front.length+(rackCommand a).size+1) []

theorem afterRackLength {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (front : List Code) :
    (afterRack a front).length=front.length+(rackCommand a).size+1 := by
  simp [afterRack,code,body,PortChart.Cmd.length,Nat.add_assoc]

def rackImage {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (d : Nat)
    (front back : List Code) (halt : Nat) :=
  Low32.Chrono.Tint.Alumni.image a (deckHead a.tab (afterRack a front) d) back halt

theorem rackImagePrefix {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (d : Nat)
    (front back : List Code) (halt : Nat) :
    ∃ tail,rackImage a d front back halt=code (rackCommand a) front (afterRack a front).length tail := by
  obtain ⟨tail,eq⟩:=normalizeSuffix a d (afterRack a front)
    (Low32.Chrono.Tint.Alumni.readyCode a.tab
      (afterNormalize a.tab (afterRack a front) d).length ++
      Low32.Chrono.Tint.Alumni.drive (deckHead a.tab (afterRack a front) d).length halt)
    (deckHead a.tab (afterRack a front) d).length back
  refine ⟨normalizeCode (StencilPort.header a.tab) d++tail,?_⟩
  unfold rackImage
  rw [normalDeckImage,eq,afterRackLength]
  simp [afterRack,code,List.append_assoc]

#print axioms rackImagePrefix
end WordRAM.FieldCPU.DonorScan
