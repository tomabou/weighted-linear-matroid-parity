import WordGrowQuietInstall
import WordGaugeOutputCampus
import WordGaugeOutputPlot

namespace WordAudit.Clock.Agenda.Send.High.Grid
open WordRAM Ordinary Native FieldCPU
open RollKernel (Recipe)
open WordRAM.Native.Flow (Dry byScan)
open FieldCPU.Repair.Reseat
open WordAudit.Sweep

set_option maxRecDepth 14000
set_option maxHeartbeats 1400000

theorem drySweep (t:TensorBlocks.Table) (p:Nat) : Dry (Seed.sectionAt t p) := by
  unfold Seed.sectionAt Seed.engine WordAudit.Sweep.source WordAudit.Sweep.block
  refine Dry.cat ?_ (Dry.cat (Dry.cat (Dry.cat (Dry.place _ _ _) ?_)
    (Dry.cat ?_ (Dry.cat (Dry.cat ?_ (Dry.place _ _ _)) (Dry.place _ _ _)))) ?_) <;> exact byScan rfl

theorem dryQuiet (marked:Nat→Nat→List Code) (p pc:Nat)
    (body:∀p pc,Dry (marked p pc)) : Dry (quietPost marked p pc) :=
  (byScan rfl : Dry (Bind.fork (p+3+(marked (p+3) pc).length))).cat
    ((body _ _).cat (byScan rfl : Dry (pulseSuffix pc)))

variable {k:Nat} (a:Recipe .rect (2*k) (4*k+1)) (g:Design)
  (marked:Nat→Nat→List Code)

theorem coldFloor : 478<coldPC a g := by
  have lo := (Native.Flow.Ext.cold a g.ex 0 g.halt).weaker
  change WordBootLinked.front.length≤coldPC a g at lo
  rw [WordBootLinked.length] at lo
  omega

theorem dryStationInit (init:Dry g.init) :
    Dry ((stationed a g marked).init) := by
  let here := sweepPc a g
  change Dry (Grid.early a g (Seed.sectionAt a.tab) (Bind.mountedAt a.tab) (quietPost marked)++
    Seed.sectionAt a.tab here)
  exact (init.cat (byScan rfl)).cat (drySweep a.tab here)

theorem dryStationThrough (body:∀p pc,Dry (marked p pc)) :
    Dry ((stationed a g marked).through) := by
  let sweep:=Seed.sectionAt a.tab
  let schedule:=Bind.mountedAt a.tab
  let post:=quietPost marked
  let dest:=selectedPc a g sweep schedule
  let ret:=headPc a g sweep schedule post
  change Dry (Origin.upgrade++(Campus.exit a dest++post (extraPc a g sweep schedule) ret))
  exact (byScan rfl : Dry Origin.upgrade).cat
    ((Native.Flow.Dry.weave _ _).cat (dryQuiet marked _ _ body))

#print axioms drySweep
#print axioms dryStationInit
#print axioms dryStationThrough
end WordAudit.Clock.Agenda.Send.High.Grid
