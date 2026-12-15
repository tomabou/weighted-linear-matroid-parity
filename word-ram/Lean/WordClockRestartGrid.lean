import WordClockRestartCost
import WordClockRestartSite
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
open WordRAM.FieldCPU.Restart (rearm rearmSize regionSize)
variable {k:Nat}

theorem rearmStarts (t:TensorBlocks.Table) (p:List Code) (ret:Nat):
    p++(rearm t p ret).drop p.length=rearm t p ret:=by
  have h:p <+: rearm t p ret:=by
    unfold rearm Restart.stage Restart.lane Restart.intoWarm Restart.throughCount
    simp only [List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨tail,h⟩:=h
  rw [←h]
  simp

variable (a:Recipe .rect (2*k) (4*k+1)) (g:Design)

/-- Resolve the destination after the caller's entire suffix. The first
pass uses an arbitrary placeholder. Only the second pass is executed. -/
def landingPC := (binary a (direct g 0)).length+g.back.length
def routed := direct g (landingPC a g)
def beforeReturn := binary a (routed a g)++g.back
def afterCode := (rearm a.tab (beforeReturn a g) (loopHead a g)).drop (beforeReturn a g).length
def relocate:Design := {routed a g with back:=g.back++afterCode a g}

theorem beforeLength : (beforeReturn a g).length=landingPC a g:=
  (List.length_append ..).trans (congrArg (·+g.back.length) (stable a g (landingPC a g) 0))

theorem landingPC_eq : landingPC a g=(binary a g).length:=by
  have eq := congrArg List.length (tailEq a g g.back)
  rw [List.length_append] at eq
  exact (congrArg (·+g.back.length) (stable a g 0 g.dest)).trans eq.symm

theorem rendered : binary a (relocate a g)=rearm a.tab (beforeReturn a g) (loopHead a g):=by
  have flip:=tailEq a (routed a g) (g.back++afterCode a g)
  rw [←List.append_assoc] at flip
  exact flip.trans (rearmStarts a.tab (beforeReturn a g) (loopHead a g))

theorem relocatedFront :
    ∃p t:List Code,p.length=(relocate a g).dest ∧
      binary a (relocate a g)=rearm a.tab p (loopHead a (relocate a g))++t:=
  ⟨beforeReturn a g,[],beforeLength a g,(rendered a g).trans (List.append_nil _).symm⟩

theorem relocatedSize :
    (binary a (relocate a g)).length=(binary a g).length+regionSize a.tab:=by
  rw [rendered,rearmSize,beforeLength,landingPC_eq]

theorem relocatedHead : loopHead a (relocate a g)=loopHead a g:=rfl
theorem relocatedRise : risePC a (relocate a g)=risePC a g:=
  congrArg (fun n=>finishAt a n+206) (samePrefix a g 0 (landingPC a g) g.dest 0)
theorem relocatedTurn : turnPC a (relocate a g)=turnPC a g:=
  congrArg (·+204) (relocatedRise a g)
theorem relocatedBranch : branch a (relocate a g)=branch a g:=
  sameLead a g (landingPC a g) g.dest
theorem relocatedTable : table a (relocate a g)=table a g:=
  sameTable a g (landingPC a g) g.dest
theorem relocatedRoute : routePC a (relocate a g)=routePC a g:=
  (selected a (relocate a g)).symm.trans ((samePortal a g (landingPC a g) g.dest).trans
    (selected a g))

theorem hookBound : loopHead a g≤(binary a g).length:=
  (mount (a:=a) (c:=g) (b:=(binary a g).length) rfl Nat.lt_two_pow_self).pos

#print axioms hookBound
#print axioms relocatedFront
#print axioms relocatedSize
end WordAudit.Clock.Agenda.Send.High.Grid

