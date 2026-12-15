import WordFieldDonorPolish
import PortChartGaugePolishFlags

/-! The numeric contact-rack setup runs the original canonical reindexing
on the consumed physical spool and then the native gate passes. In
particular, the tables produced here are not supplied by an oracle. -/
namespace WordRAM.FieldCPU.ContactPolish
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open ChartNative (Clean code)
open PortChart (Atom instr block)
open PortGauge
open PortClip (Live)
open RollKernel (Recipe)
open FiveBound (width)
open PortChart.Exit (Harvest)
open TensorBlocks (Table)
open ParityPriceDigits (count)

set_option maxRecDepth 9500
set_option maxHeartbeats 2700000
set_option linter.unusedSectionVars false

macro "atoms_safe" : tactic =>
  `(tactic| exact blockClean _ (by simp [instr,Address.price]))

theorem mapClean (side : Bool) : Clean (Reroll.sweep side) := by
  have touch : Clean Reroll.touch := Clean.seq (by atoms_safe)
    (equalClean _ _ (by atoms_safe) Clean.skip)
  have swivel : Clean Reroll.swivel := Clean.seq (by atoms_safe)
    (equalClean _ _ (by atoms_safe) (equalClean _ _ (by atoms_safe) Clean.skip))
  have lookup : Clean (Reroll.lookup side) := Clean.seq (by atoms_safe)
    (Clean.loop (fun _=>rfl) touch)
  have aim : Clean (Reroll.aim side) :=
    Clean.seq lookup (Clean.seq (by atoms_safe) (Clean.loop (fun _=>rfl) swivel))
  have emit : Clean Reroll.emitSlot := Clean.seq (writeClean 31 1) (by atoms_safe)
  exact Clean.seq (by atoms_safe) (Clean.loop (fun _=>rfl) (Clean.seq aim emit))

theorem mapsClean (t : TensorBlocks.Table) : Clean (Reroll.makeMaps t) := by
  have recover : Clean (Reroll.recover t) :=
    Clean.seq (by atoms_safe) (Clean.seq (hopClean 12 1 12) (by atoms_safe))
  have seek : Clean (Reroll.seek t) := Clean.seq (by atoms_safe) (hopClean 35 1 44)
  have w : Clean Reroll.locateOps :=
    Clean.seq (takeClean 4 24) (Clean.seq (takeClean 0 25)
      (Clean.seq (takeClean 3 14) (Clean.seq (takeClean 1 15) (takeClean 1 16))))
  have loc : Clean (Reroll.locate t) := Clean.seq seek (Clean.seq w (hopClean 25 1 1))
  exact Clean.seq (Clean.seq recover loc) (Clean.seq (mapClean true) (mapClean false))

theorem indexClean (t : TensorBlocks.Table) : Clean (Reroll.cmd t) := by
  have erase : Clean Reroll.erase := fun _=>clean.one rfl
  have publish : Clean Reroll.publish := Clean.seq (fun _=>clean.one rfl) (fun _=>clean.one rfl)
  have relay : Clean (Reroll.relay t) := Clean.seq (Clean.lift _) publish
  have output : Clean (Reroll.output t) :=
    Clean.fork (fun _=>rfl) erase (Clean.fork (fun _=>rfl) erase relay)
  have step : Clean (Reroll.step t) := Clean.seq (by atoms_safe) (Clean.seq output (by atoms_safe))
  have row : Clean (Reroll.row t) := Clean.seq (blockClean _ (by simp [Reroll.rowOps,instr,Address.price]))
    (Clean.seq (Clean.loop (fun _=>rfl) step) (by atoms_safe))
  have grid : Clean (Reroll.grid t) := Clean.seq (by atoms_safe) (Clean.loop (fun _=>rfl) row)
  have setup : Clean Reroll.setup := Clean.seq (by atoms_safe)
    (Clean.loop (fun _=>rfl) (Clean.seq (manyClean 8 64) (by atoms_safe)))
  exact Clean.seq grid (Clean.seq setup (Clean.lift _))

theorem labelClean (t : TensorBlocks.Table) : Clean (Polish.relabel t) := by
  have bases : Clean (PortChart.Replay.bases t) := Clean.seq (by atoms_safe)
    (Clean.seq (hopClean _ _ _) (hopClean _ _ _))
  have retreat : Clean (PortChart.Replay.retreat 21 5) := by
    apply blockClean
    intro x m
    simp only [List.mem_replicate] at m
    rcases m with ⟨_,rfl⟩
    rfl
  have loc : Clean (Polish.locate t true) := Clean.seq bases (Clean.seq (by atoms_safe) (Clean.seq retreat
    (Clean.seq (by atoms_safe) (hopClean 27 21 1))))
  have seq : Clean (Polish.sequence 2) :=
    Clean.seq (by atoms_safe) (Clean.loop (fun _=>rfl) (Clean.seq (by atoms_safe) (manyClean 32 2)))
  exact Clean.seq loc seq

theorem resetClean (t : TensorBlocks.Table) : Clean (Polish.pivotReset t) :=
  Clean.seq (Clean.seq (mapsClean t) (indexClean t)) (labelClean t)

def rackCommand {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) :=
  PortChart.seq (Polish.pivotReset a.tab) (Polish.command a)

theorem rackClean {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) : Clean (rackCommand a) :=
  Clean.seq (resetClean a.tab) (polishClean a)


#print axioms rackClean
end WordRAM.FieldCPU.ContactPolish
