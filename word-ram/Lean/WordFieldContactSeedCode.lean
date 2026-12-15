import WordFieldDonorPolish
import PortSeedEntry

/-! The old-matching pass writes fresh gate cards using only numerical
addresses and field-side mask bits. No selection advice, or old huge
prices, are needed by the compiled card producer. -/
namespace WordRAM.FieldCPU.ContactSeed
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open ChartNative (Clean)
open ContactPolish (blockClean manyClean hopClean steerClean copyClean)
open PortChart (Atom instr block)
open PortTwin.Seed
set_option maxRecDepth 8800
set_option maxHeartbeats 510000
set_option linter.unusedSectionVars false

macro "seed_atoms" : tactic =>
  `(tactic| exact blockClean _ (by simp [instr,Address.price]))

theorem seekClean (t : TensorBlocks.Table) : Clean (PortGauge.Reroll.seek t) :=
  .seq (by seed_atoms) (hopClean 35 1 44)

theorem readClean (t : TensorBlocks.Table) : Clean (read t) := by
  have move : Clean PortTwin.Seed.move :=
    .seq (.seq (blockClean _ (by simp [PortTwin.Seed.setup,instr,Address.price])) (manyClean 35 9)) (by seed_atoms)
  have lead : Clean (leading t) := .seq (.seq (steerClean t) (seekClean t)) move
  have prep : Clean (prep t) := .seq lead (blockClean _ (by simp [publish,instr,Address.price]))
  have address : Clean address := .seq (.seq (by seed_atoms) (hopClean 13 14 1)) (by seed_atoms)
  have stream : Clean stream := .loop (fun _=>rfl) (.seq address address)
  have report : Clean (report t) := .seq (.seq (seekClean t) (manyClean 35 13)) (by seed_atoms)
  exact .seq (.seq prep stream) report

theorem differClean (d r : Nat) : Clean (difference d r) :=
  .seq (by seed_atoms) (.loop (fun _=>rfl) (by seed_atoms))

theorem inspectClean : Clean PortTwin.Seed.inspect := by
  have cases0 : Clean visit := .seq (blockClean _ (by simp [PortTwin.Seed.next,instr,Address.price]))
    (.fork (fun _=>rfl) .skip (blockClean _ (by simp [pick,instr,Address.price])))
  have seek : Clean seek := .seq (by seed_atoms) (.loop (fun _=>rfl) cases0)
  exact .seq (.seq (.seq (blockClean _ (by simp [peek,instr,Address.price])) copyClean) seek)
    (.seq (differClean 13 17) (differClean 15 18))

theorem commandClean (t : TensorBlocks.Table) : Clean (command t) := by
  have walk : Clean walk := .loop (fun _=>rfl) (.seq inspectClean (blockClean _ (by simp [stamp,instr,Address.price])))
  have raw : Clean raw := .seq (.seq (by seed_atoms) (differClean 13 17)) (by seed_atoms)
  have restore : Clean restore := .seq (by seed_atoms) (.loop (fun _=>rfl) (.seq raw raw))
  exact .seq (.seq (readClean t) walk) restore

#print axioms commandClean
end WordRAM.FieldCPU.ContactSeed
