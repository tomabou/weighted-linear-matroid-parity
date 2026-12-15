import WordFieldDonorDriven

/-! Every live branch target of the stationary sweep is a constant
in the same binary. One length bound suffices for its fixed PC budget. -/
namespace WordRAM.FieldCPU.DonorScan
open WordRAM Native RollKernel
open WordRAM.Native.Low32.Chrono.Tint

set_option maxHeartbeats 200000
set_option maxRecDepth 8100

theorem driveBounds_ofLength {l n : Nat} (a : Recipe .rect (2*l) (4*l+1)) (front back : List Code)
    (halt : Nat) (all : (Alumni.image a front back halt).length≤n) :
    DriveBounds a front halt n := by
  let lead:=Alumni.prelude front halt
  have sh : lead.length=front.length+75 := Alumni.shortLength ..
  have lh : (archiveFront lead front.length).length=front.length+79 := Alumni.longLength ..
  have cf : candidate a.tab (archiveFront lead front.length) (failAt lead)=
      (archiveFront lead front.length).length+1+(PortGauge.Seek.scan a.tab).size+1 := by
    unfold candidate decideAt deck entry
    simp only [List.length_append,List.length_cons,List.length_nil]
  have pf : (stampedFront a.tab (archiveFront lead front.length) (failAt lead)).length=
      candidate a.tab (archiveFront lead front.length) (failAt lead)+9+2 := stampedLength ..
  have r : renewPC a lead front.length=
      candidate a.tab (archiveFront lead front.length) (failAt lead)+9+2+(PortGauge.cmd a).size+1 := by
    unfold renewPC
    rw [pf]
  obtain ⟨len,eq⟩ := archiveCutpoint a lead front.length back
  change (archiveImage a lead front.length back).length≤n at all
  rw [eq,List.length_append,List.length_append] at all
  have length0 : (stampedImage a (archiveFront lead front.length) (failAt lead)
      (renewPC a lead front.length) []).length=renewPC a lead front.length := len
  change (stampedImage a (archiveFront lead front.length) (failAt lead)
    (renewPC a lead front.length) []).length+2+back.length≤n at all
  rw [length0,r] at all
  have ret : Alumni.returnPC a front halt≤n := by
    change renewPC a lead front.length+1≤n
    rw [r]
    omega
  have short : failAt lead=front.length+78 := by unfold failAt;omega
  have dk : (deck (archiveFront lead front.length) (failAt lead)).length=(archiveFront lead front.length).length+1 := by
    simp [deck,entry]
  refine ⟨?_,?_,?_,?_,?_,ret⟩
  · omega
  · change candidate a.tab (archiveFront lead front.length) (failAt lead)≤n
    omega
  · change (deck (archiveFront lead front.length) (failAt lead)).length≤n
    omega
  · change candidate a.tab (archiveFront lead front.length) (failAt lead)+9+2≤n
    omega
  change failAt lead≤n
  omega

#print axioms driveBounds_ofLength
end WordRAM.FieldCPU.DonorScan
