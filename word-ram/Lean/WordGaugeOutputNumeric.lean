import WordGaugeOutputDry
import WordFieldDonorScan
import WordFieldContactPivot
import WordFieldDonorPolish
import WordFieldDonorRackCode
import WordFieldContactMapSetup
import WordFieldContactCardHead
import WordFieldContactSeedCode
import WordFieldContactTwin
import WordFieldContactApply

namespace WordRAM.Native.Flow.Numeric
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open PortChart (Atom instr block)
open RollKernel (Recipe)
set_option maxRecDepth 9200
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false

theorem orientedDry {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (r : Bool) :
    DryCmd (PortGauge.oriented a r) :=
  DryCmd.seq (DryCmd.lift (StencilPivotBuild.probe a.tab))
    (DryCmd.fork (fun _=>rfl) DryCmd.skip
      (DryCmd.seq (DryCmd.lift (StencilGaugeBuild.finish a.tab r)) (DryCmd.lift (PortDispatch.cmd a))))

theorem cmdDry {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) : DryCmd (PortGauge.cmd a) :=
  DryCmd.fork (fun _=>rfl) (orientedDry a false) (orientedDry a true)


open PortGauge
theorem equalDry (i j : Nat) {a b : PortChart.Cmd} (c : DryCmd a) (d : DryCmd b) :
    DryCmd (PortChart.equal i j a b) := DryCmd.fork (fun _=>rfl) (DryCmd.fork (fun _=>rfl) c d) d

theorem manyDry (d k : Nat) : DryCmd (PortChart.Replay.many d k) := DryCmd.block _

theorem hopDry (d s k : Nat) : DryCmd (PortChart.Replay.hop d s k) := by
  unfold PortChart.Replay.hop
  apply DryCmd.seq (DryCmd.block _)
    (DryCmd.loop (fun _=>rfl) (DryCmd.seq (manyDry d k) (DryCmd.block _)))

theorem steerDry (t : TensorBlocks.Table) : DryCmd (Deck.steer t) := by
  unfold Deck.steer
  exact DryCmd.seq (DryCmd.seq (DryCmd.block _) (hopDry 40 1 12))
    (DryCmd.block _)

theorem takeDry (i j : Nat) : DryCmd (Reroll.takeWord i j) := by
  exact DryCmd.seq (manyDry 35 i) (DryCmd.block _)

theorem writeDry (r s : Nat) : DryCmd (Form.write r s) :=
  DryCmd.seq (DryCmd.block _) (manyDry 27 s)

theorem startDry (t : TensorBlocks.Table) (o : Nat) : DryCmd (Polish.beginAt t o) := by
  have seek : DryCmd (Reroll.seek t) :=
    DryCmd.seq (DryCmd.block _) (hopDry 35 1 44)
  have anchor : DryCmd (Form.anchor t) := by
    unfold Form.anchor
    exact DryCmd.seq (DryCmd.block _)
      (DryCmd.seq (hopDry 27 1 12) (DryCmd.seq (writeDry 26 1) (writeDry 18 1)))
  exact DryCmd.seq (DryCmd.seq (DryCmd.seq seek (takeDry o 26)) (takeDry 1 18)) (DryCmd.seq anchor (steerDry t))

theorem pullDry (d : Nat) : DryCmd (Deck.pull d) := DryCmd.block _

theorem fieldsDry : DryCmd Deck.fields := by
  have f : DryCmd Deck.fill := DryCmd.block _
  unfold Deck.fields
  exact DryCmd.seq (pullDry 24) (DryCmd.seq (pullDry 25) (DryCmd.seq (pullDry 28)
    (DryCmd.seq (pullDry 37) (DryCmd.seq (pullDry 30) (DryCmd.seq (pullDry 36) (DryCmd.seq (pullDry 27) f))))))

theorem chooseDry : DryCmd Polish.choose :=
  DryCmd.fork (fun _=>rfl) (DryCmd.block _)
    (DryCmd.block _)

theorem copyDry : DryCmd Deck.copy := by
  have b (j : Nat) : DryCmd (Deck.bit j) := DryCmd.block _
  have select : DryCmd Deck.xor := equalDry _ _ (b _) (b _)
  have read : DryCmd Deck.fetch := DryCmd.block _
  have send : DryCmd Deck.output := DryCmd.block _
  exact DryCmd.loop (fun _=>rfl) (DryCmd.seq (DryCmd.seq read select) send)

theorem prepareDry (col : Bool) : DryCmd (Polish.prepare col) := by
  have halt : DryCmd (Polish.disable col) :=
    DryCmd.seq (DryCmd.seq (DryCmd.block _) (hopDry 33 (Polish.index col) 1))
      (DryCmd.block _)
  exact DryCmd.seq (DryCmd.seq (DryCmd.seq fieldsDry chooseDry) copyDry) halt

theorem halfDry {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (col : Bool) :
    DryCmd (Polish.half a col) :=
  DryCmd.seq (DryCmd.seq (prepareDry col) (cmdDry a)) (steerDry a.tab)

theorem polishDry {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) : DryCmd (Polish.command a) := by
  have pair : DryCmd (Polish.pair a) := DryCmd.seq (halfDry a false) (halfDry a true)
  have fwd : DryCmd (Polish.fwd a) :=
    DryCmd.loop (fun _=>rfl) (DryCmd.seq pair (DryCmd.block _))
  have revs : DryCmd (Polish.revs a) :=
    DryCmd.loop (fun _=>rfl) (DryCmd.seq (DryCmd.block _) pair)
  exact DryCmd.seq (DryCmd.seq (startDry _ _) fwd) (DryCmd.seq (startDry _ _) revs)


theorem mapDry (side : Bool) : DryCmd (Reroll.sweep side) := by
  have touch : DryCmd Reroll.touch := DryCmd.seq (DryCmd.block _)
    (equalDry _ _ (DryCmd.block _) DryCmd.skip)
  have swivel : DryCmd Reroll.swivel := DryCmd.seq (DryCmd.block _)
    (equalDry _ _ (DryCmd.block _) (equalDry _ _ (DryCmd.block _) DryCmd.skip))
  have lookup : DryCmd (Reroll.lookup side) := DryCmd.seq (DryCmd.block _)
    (DryCmd.loop (fun _=>rfl) touch)
  have aim : DryCmd (Reroll.aim side) :=
    DryCmd.seq lookup (DryCmd.seq (DryCmd.block _) (DryCmd.loop (fun _=>rfl) swivel))
  have emit : DryCmd Reroll.emitSlot := DryCmd.seq (writeDry 31 1) (DryCmd.block _)
  exact DryCmd.seq (DryCmd.block _) (DryCmd.loop (fun _=>rfl) (DryCmd.seq aim emit))

theorem mapsDry (t : TensorBlocks.Table) : DryCmd (Reroll.makeMaps t) := by
  have recover : DryCmd (Reroll.recover t) :=
    DryCmd.seq (DryCmd.block _) (DryCmd.seq (hopDry 12 1 12) (DryCmd.block _))
  have seek : DryCmd (Reroll.seek t) := DryCmd.seq (DryCmd.block _) (hopDry 35 1 44)
  have w : DryCmd Reroll.locateOps :=
    DryCmd.seq (takeDry 4 24) (DryCmd.seq (takeDry 0 25)
      (DryCmd.seq (takeDry 3 14) (DryCmd.seq (takeDry 1 15) (takeDry 1 16))))
  have loc : DryCmd (Reroll.locate t) := DryCmd.seq seek (DryCmd.seq w (hopDry 25 1 1))
  exact DryCmd.seq (DryCmd.seq recover loc) (DryCmd.seq (mapDry true) (mapDry false))

theorem indexDry (t : TensorBlocks.Table) : DryCmd (Reroll.cmd t) := by
  have erase : DryCmd Reroll.erase := fun _=>DryRaw.one rfl
  have publish : DryCmd Reroll.publish := DryCmd.seq (fun _=>DryRaw.one rfl) (fun _=>DryRaw.one rfl)
  have relay : DryCmd (Reroll.relay t) := DryCmd.seq (DryCmd.lift _) publish
  have output : DryCmd (Reroll.output t) :=
    DryCmd.fork (fun _=>rfl) erase (DryCmd.fork (fun _=>rfl) erase relay)
  have step : DryCmd (Reroll.step t) := DryCmd.seq (DryCmd.block _) (DryCmd.seq output (DryCmd.block _))
  have row : DryCmd (Reroll.row t) := DryCmd.seq (DryCmd.block _)
    (DryCmd.seq (DryCmd.loop (fun _=>rfl) step) (DryCmd.block _))
  have grid : DryCmd (Reroll.grid t) := DryCmd.seq (DryCmd.block _) (DryCmd.loop (fun _=>rfl) row)
  have setup : DryCmd Reroll.setup := DryCmd.seq (DryCmd.block _)
    (DryCmd.loop (fun _=>rfl) (DryCmd.seq (manyDry 8 64) (DryCmd.block _)))
  exact DryCmd.seq grid (DryCmd.seq setup (DryCmd.lift _))


open WordRAM.FieldCPU.ContactSeed (mapSetup mapBegin mapEnd)
theorem mapSetupDry (t : TensorBlocks.Table) : DryCmd (mapSetup t) := by
  have a : DryCmd (mapBegin t) := DryCmd.block _
  have b : DryCmd (mapEnd t) := DryCmd.block _
  exact .seq (.seq a (hopDry 27 (StencilPort.header t) 34)) b


section
open WordRAM.FieldCPU.ContactSeed.CardWords (materialize stream)
theorem materializeDry : DryCmd materialize := by
  apply DryCmd.seq
  · change DryCmd (stream 24 [32,33,34,30])
    unfold stream
    apply DryCmd.seq (DryCmd.block _)
    apply DryCmd.seq (DryCmd.block _)
    apply DryCmd.seq (DryCmd.block _)
    apply DryCmd.seq (DryCmd.block _)
    exact .skip
  exact DryCmd.block _


end
section
open PortTwin.Seed
theorem seekDry (t : TensorBlocks.Table) : DryCmd (PortGauge.Reroll.seek t) :=
  .seq (DryCmd.block _) (hopDry 35 1 44)

theorem readDry (t : TensorBlocks.Table) : DryCmd (read t) := by
  have move : DryCmd PortTwin.Seed.move :=
    .seq (.seq (DryCmd.block _) (manyDry 35 9)) (DryCmd.block _)
  have lead : DryCmd (leading t) := .seq (.seq (steerDry t) (seekDry t)) move
  have prep : DryCmd (prep t) := .seq lead (DryCmd.block _)
  have address : DryCmd address := .seq (.seq (DryCmd.block _) (hopDry 13 14 1)) (DryCmd.block _)
  have stream : DryCmd stream := .loop (fun _=>rfl) (.seq address address)
  have report : DryCmd (report t) := .seq (.seq (seekDry t) (manyDry 35 13)) (DryCmd.block _)
  exact .seq (.seq prep stream) report

theorem differDry (d r : Nat) : DryCmd (difference d r) :=
  .seq (DryCmd.block _) (.loop (fun _=>rfl) (DryCmd.block _))

theorem inspectDry : DryCmd PortTwin.Seed.inspect := by
  have cases0 : DryCmd visit := .seq (DryCmd.block _)
    (.fork (fun _=>rfl) .skip (DryCmd.block _))
  have seek : DryCmd seek := .seq (DryCmd.block _) (.loop (fun _=>rfl) cases0)
  exact .seq (.seq (.seq (DryCmd.block _) copyDry) seek)
    (.seq (differDry 13 17) (differDry 15 18))

theorem seedDry (t : TensorBlocks.Table) : DryCmd (command t) := by
  have walk : DryCmd walk := .loop (fun _=>rfl) (.seq inspectDry (DryCmd.block _))
  have raw : DryCmd raw := .seq (.seq (DryCmd.block _) (differDry 13 17)) (DryCmd.block _)
  have restore : DryCmd restore := .seq (DryCmd.block _) (.loop (fun _=>rfl) (.seq raw raw))
  exact .seq (.seq (readDry t) walk) restore


end
section
open PortTwin
theorem twinDry {l : Nat} (B : Recipe .rect (2*l) (4*l+1)) : DryCmd (PortTwin.cmd B) := by
  have choose (col : Bool) : DryCmd (PortTwin.choose col) :=
    .fork (fun _=>rfl) (DryCmd.block _)
      (DryCmd.block _)
  have half (col : Bool) : DryCmd (PortTwin.half B col) :=
    .seq (.seq (.seq (.seq fieldsDry copyDry) (choose col)) (.seq (.lift _) (.lift _))) (steerDry B.tab)
  exact .seq (steerDry B.tab) (.loop (fun _=>rfl) (.seq (.seq (half false) (half true))
    (DryCmd.block _)))


end
section
open WordRAM.FieldCPU.ContactApply (command)
theorem applyDry {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) : DryCmd (command a) :=
  .seq (.lift _) (.loop (fun _=>rfl) (.seq (.lift _) (.seq (.lift _) (.seq (.lift _) (.lift _)))))


end
theorem donorDry (t:TensorBlocks.Table) : DryCmd (PortGauge.Seek.scan t) :=
  .seq (.block _) (.seq (.fork (fun _=>rfl) (.block _) (.block _)) (.lift _))

#print axioms seedDry
#print axioms applyDry
#print axioms twinDry
#print axioms polishDry
end WordRAM.Native.Flow.Numeric
