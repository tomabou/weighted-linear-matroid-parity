import WordGaugeOutputBoot
import WordGaugeGridDry
import WordClockRestartGrid

namespace WordRAM.Native.Flow
open WordRAM.FieldCPU RollKernel
open WordAudit.Clock.Agenda.Send.High
open Numeric
set_option maxRecDepth 14400
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
variable {k:Nat} {f xs ys zs back:List Code} (a:Recipe .rect (2*k) (4*k+1))

theorem DryCmd.rebuild (T:TensorBlocks.Table):DryCmd (Restart.warm T):=by
  have words : DryCmd (Restart.Maps.words T) :=
    .seq (.seq (.seq (.seq (DryCmd.block _) (hopDry 26 (StencilPort.header T) 35))
      (hopDry 27 (StencilPort.header T) 40)) (hopDry 28 (StencilPort.header T) 41)) (DryCmd.block _)
  have maps : DryCmd Restart.Maps.scan :=
    DryCmd.loop (fun _=>rfl) (DryCmd.fork (fun _=>rfl) (DryCmd.block _)
      (DryCmd.fork (fun _=>rfl) (DryCmd.block _) (DryCmd.block _)))
  exact .seq (.seq words maps) (indexDry T)

theorem Dry.restartSky (T:TensorBlocks.Table) (front:List Code):Dry (Restart.sky T front):=by
  simp only [Restart.sky,Pane.Restart.code,Pane.Restart.program,Pane.Restart.Plant.runCode,
    Dry.cat_iff,Dry.weave,true_and,and_true]
  repeat' first | apply And.intro | exact byScan rfl

theorem Ext.rearm (T:TensorBlocks.Table) (front:List Code) (ret:Nat):
    Ext front (Restart.rearm T front ret):=by
  unfold Restart.rearm Restart.stage Restart.lane Restart.intoWarm Restart.throughCount
  have begin:Ext front (Restart.intoWarm front):=
    ((Ext.refl _).extend (byScan rfl)).extend (byScan rfl)
  exact ((((begin.extend ((DryCmd.rebuild T).body _)).extend (byScan rfl)).extend
      (Dry.restartSky _ _)).extend (byScan rfl)).extend (byScan rfl)

theorem Dry.afterCode (g:Grid.Design):Dry (Grid.afterCode a g):=
  (Ext.rearm _ _ _).drop

theorem Ext.relocated (g:Grid.Design) (s:Dry g.rest) (x:Dry g.extra) (b:Dry g.back):
    Ext (Grid.lead a (Grid.relocate a g)) (Grid.binary a (Grid.relocate a g)):=
  Ext.grid a _ s x (b.cat (Dry.afterCode a g))

#print axioms Dry.afterCode
#print axioms Ext.relocated
end WordRAM.Native.Flow

