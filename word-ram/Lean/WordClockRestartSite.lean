import WordGrowCampus
namespace WordAudit.Clock.Agenda.Send.High.Grid
open WordRAM WordRAM.Native WordRAM.FieldCPU
open WordRAM.FieldCPU.ContactSeed WordRAM.FieldCPU.ContactSeed.Returning
open Low32.Chrono.Tint Consult.Track
open RollKernel (Recipe)
open Consult.Track.Flow.Fuse.Stage.Warm
open Portal.Track (fullProgram writers headPC stationed program anchor)

open Consult.Track.Flow.Fuse
open Consult.Track.Flow (turnLen wakeLen lengthBlock renewLength)
open Consult.Track.Flow.Fuse.Stage.Warm (afterLen)
set_option maxHeartbeats 1800000
set_option maxRecDepth 9200
variable {k:Nat} {a₀ a₁ t₀ t₁:List Code}
theorem rampLenOf (a:Recipe .rect (2*k) (4*k+1)) (d:Nat) (h₁:t₀.length=t₁.length) (h:a₀.length=a₁.length):
    (ramp a d a₀ t₀ []).length=(ramp a d a₁ t₁ []).length:=by
  unfold ramp historical built repairImage ContactPeel.installedImage
  apply archLen
  simp only [Alumni.contactHead,Alumni.launchLength,DonorScan.normalizeLen,ContactPeel.renewedInputLen,
    ContactPeel.renewedLen,ContactPeel.exitPC,ContactPeel.rackEntryLength,ContactPeel.rackEntry,
    ContactPeel.peelLength,ContactPeel.pivotAt,ContactPeel.bitmapLength,DonorScan.rackInput,
    List.length_append,afterRepair,Alumni.Flag.Fresh.patchLen,afterInstallLen,copiedLength,
    copiedAt,Returning.length,stair,stepLength,h,h₁]


variable (a:Recipe .rect (2*k) (4*k+1)) (g:Design)
def direct (g:Design) (dest:Nat):Design:={g with dest,back:=[]}

theorem samePrefix (q d e r:Nat):
    (prefixAt a (direct g d) q r).length=(prefixAt a (direct g e) q r).length:=by
  unfold prefixAt
  rw [(onClock ..).1,(onClock ..).1]
  exact rampLenOf a _ rfl rfl

theorem sameLead (d e:Nat):
    (lead a (direct g d)).length=(lead a (direct g e)).length:=by
  rw [leadLen,leadLen];exact samePrefix a g 0 d e 0

theorem samePortal (d e:Nat):
    (portal a (direct g d) (lead a (direct g d))).length=
    (portal a (direct g e) (lead a (direct g e))).length:=by
  unfold portal
  apply warmLen a _ _ (sameLead a g d e)
  simp only [suffixAt,services,List.length_append,afterLen,wakeLen,turnLen];rfl

theorem sameTable (d e:Nat):table a (direct g d)=table a (direct g e):=by
  unfold table
  rw [samePortal a g d e];rfl

theorem sameLibrary (d e:Nat):(libraryAt a (direct g d)).length=(libraryAt a (direct g e)).length:=by
  simp only [libraryAt,Stage.Joint.book,List.length_append,lengthBlock,renewLength,
    samePortal a g d e];rfl

theorem asFull (c:Design):
    binary a c=fullProgram a (libraryAt a c) (table a c) c.out c.back:=rfl

theorem tailEq (back:List Code):
    binary a {g with back}=binary a {g with back:=[]}++back:=by
  rw [asFull,asFull]
  change fullProgram a (libraryAt a g) (table a g) g.out back=
    fullProgram a (libraryAt a g) (table a g) g.out []++back
  unfold fullProgram stationed program executable library anchor
  simp only [List.append_assoc,List.append_nil]

theorem stable (d e:Nat):
    (binary a (direct g d)).length=(binary a (direct g e)).length:=by
  rw [asFull,asFull,sameTable a g d e]
  exact subLen _ _ _ (sameLibrary a g d e)

#print axioms stable
end WordAudit.Clock.Agenda.Send.High.Grid

