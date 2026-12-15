import WordClockRestartBack
namespace WordRAM.FieldCPU.Restart
open Lean.Grind WordRAM Native Ordinary ParityCode ParityRectRun
open WordRelative.Source (Reach contactAt after cycle)
open PortChart.Exit PortChart.Exit.RoundState.Rotor
open PortBill (physical)
open PortClip (Live)
open StencilPort (header)
open StencilStartup (directory)
open FiveBound (width)
open RollCode (Tape pack)
open RollKernel (Recipe)
open WordRAM.Native.Low32.Chrono.Tint
open WordRAM.Native.Low32.Chrono.Tint.Alumni (Stowed)
open WordRAM.Native.Consult.Track.Flow (Hold)
open Count (readCounts targets)
open WordRAM.Native.Consult.Track.Flow.Bank (series price)
open WordBootAuxCPU (atPC)
open WordOrbit.Address (axes initial)
open PortController (grand)
open WordAudit.Clock.Agenda
open PortChart (tape)
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u}
  {b f n dest l R w K : Nat} {X : Ctrl F P} {H : File b} {C : Codec F f} {S : FiveStore.Store F}
local notation "NN" => physical u.n
local notation "XX" => (after c)

def regionSize (T:TensorBlocks.Table):Nat:=
  3+15+(warm T).size+1+Pane.Restart.length (header T)+17+
    WordAudit.Foreign.Weave.width (Pane.Restart.Plant.combined (header T))+3

theorem rearmSize (T:TensorBlocks.Table) (front:List Code) (ret:Nat):
    (rearm T front ret).length=front.length+regionSize T:=by
  have len:destination T front=front.length+3+15+(warm T).size+1:=by
    rw [destination,lane,List.length_append,ChartNative.body,List.length_map,(warm T).length,
      bankLen,countsLen]
  simp only [rearm,List.length_append,List.length_singleton,throughStage,
    Pane.Restart.outPC,Pane.Restart.Plant.finishAt,len]
  have sz:signed.length=2:=rfl
  rw [sz]
  unfold regionSize
  omega

theorem startIn (T:TensorBlocks.Table) (front:List Code) (ret:Nat) (back:List Code):
    front.length≤(rearm T front ret++back).length:=by
  rw [List.length_append,rearmSize];omega

theorem due_le (T:TensorBlocks.Table) (u:Input F P):due T u≤outgoing T u:=
  Nat.le_add_right _ _

theorem capOut (T:TensorBlocks.Table) (legal:u.Legal):
    outgoing T u≤(StencilPivotBuild.price T+3000000)*(NN*(NN*width u.n)):=by
  obtain ⟨pos,wide,_⟩:=WordAudit.sizes legal
  have p:1≤NN:=by omega
  have w:1≤width u.n:=FiveBound.width_pos (by unfold physical at p;omega)
  have a:=Pane.Restart.quadraticBill legal
  have e:price targets NN=2*(2+15*(NN+1))+1:=by
    change (2+15*(NN+1))+(2+15*(NN+1)+1)=_;omega
  unfold outgoing due warmFee PortGauge.Reroll.cost
  rw [e,Nat.add_mul (StencilPivotBuild.price T) 3000000,Nat.add_mul (StencilPivotBuild.price T) 516]
  have lo:NN≤NN*NN:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left NN p
  have hi:NN*NN≤NN*(NN*width u.n):=by
    rw [←Nat.mul_assoc]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (NN*NN) w
  rw [Nat.mul_assoc 710000,Nat.mul_add (NN+1) NN 1,Nat.mul_one,Nat.add_mul,Nat.one_mul] at a
  omega

#print axioms rearmSize
#print axioms capOut
end WordRAM.FieldCPU.Restart

