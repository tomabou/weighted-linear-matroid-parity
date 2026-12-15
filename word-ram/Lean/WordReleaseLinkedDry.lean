import WordReleaseLinkedImage
import WordGaugeOutputDry
import WordGaugeOutputWindow

namespace WordRAM.Native.Flow
open WordRAM Native Ordinary ParityCode FieldCPU
open WordAudit.Schur WordAudit.Pairs PortChart
open ParityRectRun (jump)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000

private theorem litDry (r n:Nat) : DryCmd (PortChart.block [.lit r n]) :=
  DryCmd.block _

theorem releaseSenseDry (t:TensorBlocks.Table) : DryCmd (WordAudit.Schur.sense t) := by
  exact DryCmd.seq (DryCmd.lift _) (DryCmd.fork (fun _=>rfl)
    (DryCmd.seq (DryCmd.lift _) (DryCmd.fork (fun _=>rfl) (litDry 21 0) (litDry 21 1))) (litDry 21 1))

theorem releaseHitDry (t:TensorBlocks.Table) : DryCmd (hitSense t) := by
  unfold hitSense rawSense
  exact DryCmd.seq (litDry 20 0) (DryCmd.fork (fun _=>rfl) (litDry 21 0)
    (DryCmd.seq (DryCmd.lift _) (DryCmd.fork (fun _=>rfl)
      (DryCmd.seq (DryCmd.lift _) (DryCmd.fork (fun _=>rfl) (litDry 21 0) (litDry 21 1))) (litDry 21 1))))

theorem Ext.releaseFlags (front tail:List Code) (t:TensorBlocks.Table) (after:Dry tail) :
    Ext front (finishFlagsCode front tail t) := by
  rw [flagsAppend]
  refine (Ext.refl front).extend ?_
  exact (((((releaseHitDry t).body _).cat (byScan rfl)).cat (byScan rfl)).cat (byScan rfl)).cat after

theorem Ext.scratchRelease (front:List Code) (t:TensorBlocks.Table) :
    Ext front (scratchFirst front t) := by
  unfold scratchFirst receiving
  rw [splice]
  unfold Reply.attach Mating.link Lane.scanned stagedAt inside
  simp only [List.append_assoc]
  apply (Ext.refl front).extend
  unfold rest Mating.place
  simp only [List.append_assoc]
  repeat first | apply Dry.cat | exact (releaseSenseDry t).body _ | exact (peelDry t PeelSolve.cmd _).map | exact byScan rfl

theorem Ext.linkedRelease (front tail:List Code) (t:TensorBlocks.Table) (restore:Code)
    (noEmit:prints restore=false) (after:Dry tail) :
    Ext front (linked front tail t restore) := by
  have q:Dry [restore] := fun _ m => (List.mem_singleton.mp m).symm ▸ noEmit
  exact ((Ext.scratchRelease front t).extend q).trans (Ext.releaseFlags _ _ _ after)

/-- Restore the empty-result invariant from the actual run once the
enclosing compiler has bounded its output-only region. -/
theorem releaseBlank {F P:Type} [Lean.Grind.Field F] [DecidableEq F] {b f pc q:Nat}
    {C:Codec F f} {I:InputROM b f} {prog:List Code} {σ:State b f} {H Y:File b} {v:Ctrl F P}
    {closed:Nat→Prop} (flow:Good b closed 0 prog)
    (run:Run C I prog ⟨σ,H⟩ (.step (state C Y (jump v pc))) q)
    (start:σ.out=[]) (exit:¬closed (idx b pc).val) : v.result=[] :=
  List.map_eq_nil_iff.mp ((output flow run exit).trans start)

#print axioms Ext.linkedRelease
#print axioms releaseBlank
end WordRAM.Native.Flow
