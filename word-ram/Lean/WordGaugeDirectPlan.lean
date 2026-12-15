import WordGaugeDirectClock
import WordGaugeDirectUse
import WordSpotBoundary

namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
open Cycle (loc)
open Lean.Grind ParityCode FieldCPU ForestLine.Executable PortChart.Exit PortChart.Exit.RoundState.Rotor
open PortController (grand)
open StencilPort (header)
open Pane (address)
open Shelf (height cells lbuf rbuf)
open WordClockMin (task)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open Alarm (ReadyClock)
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {D N p n b f pc g h z i j k m R w K:Nat} {x:Sheet F P} {u:ParityCode.Input F P} {sc:Scalars P}
  {C:Codec F f} {I:InputROM b f} {prog:List Code} {σ τ υ δ:State b f} {H:File b}
  {name:Nat→Nat} {tab:TensorBlocks.Table}


open Low32
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (LowNext capped)
variable {t:Slots} {B:File b} {γ:State b f}

open RollCode (Tape pack)
open Spot (Cabinet Receivers kind high)
open Arena (liftTape)
variable {X:RollCode.Tape F} {control:Ctrl F P} {A:Virtual.Feed.Map}

open StencilRelink (Buffer)
open Virtual.Feed (Quoted rows)
open Consult.Track.Live (Panel)
open WordAudit.Clock.Agenda (shift)
variable {dec:Coord→Option Nat} {V:Store} {M:Nat→Int} {L U:Nat→Nat} {S:FiveStore.Store F}
  {stage w:Nat} {β:State b f}

open Consult.Track.Flow.Grow (Posted)
open StencilStartup (directory)
open PortBill (physical)
open FieldCPU.Gift.Restore (highWidth highRows)
variable {top:Nat} {Q:WordRAM.Native.Consult.Roster.Slots} {D₀:Nat→Nat}

open Consult.Track (Roots Pointers)
open Consult (Display Stops)
open RollKernel (Recipe)
open FiveBound
open WordAudit.Clock.Agenda (population)
variable {recipe:Recipe .rect (2*k) (4*k+1)} {weights:Ix b→Word b}
  {ret out hit exit d:Nat} {lane:Bool} {Z:RollCode.Tape F} {stock:File b}

open Consult.Track.Flow.Grow (History digits)
open Consult.Cross (Weak)
open Chrono Chrono.Tint
open Bias.Pay.Cycle (Rooted)
open WordOrbit.Address (axes)
variable {meet rise quiet mid:Nat} {J Y:File b}

open FieldCPU.Repair.Reseat (At)


open Consult.Track.Flow (Flags)
open Consult.Track.Flow.Grow (Standing)
open Reentry (ReadyFile)
open WordBootAuxCPU (atPC)
open Selector (warm)


open FieldCPU.Gift.Restore (Open Keeps)
open Consult.Cross (FrameIn forkAt)
open Bias.Pay.Cycle (tailCode rawBill closeCount donor labelAtRow finish)
open WordOrbit (Contact)
open FieldCPU.Seal (slot)
open FieldCPU.ContactSeed
open Consult.Track.Flow.Grow (baseAt)
open Consult.Track (preFee)
variable {q W maxRows:Nat}



theorem roomAt {ops:List Code} (h:At pc ops prog):pc+ops.length≤prog.length:=by
  obtain ⟨f,b,rfl,rfl⟩:=h
  rw [List.length_append,List.length_append,←Nat.add_assoc]
  exact Nat.le_add_right ..

theorem probePlan (a:Recipe .rect (2*k) (4*k+1)) (d:Nat) (ex:Joined.Exits)
    (resume halt alt q dest rise seedPc:Nat) (init middle through back:List Code):
    let pc:=(campusFront a ex resume halt alt init middle through).length
    let prog:=assembledClock a d ex resume halt alt q dest rise seedPc init middle through back
    rise≤prog.length → ProbePlan a prog pc (successAt a pc) rise q:=by
  intro pc prog no
  obtain ⟨_,site,miss,_,hit,_,_,_⟩:=onClock a d ex resume halt alt q dest rise seedPc
    init middle through back
  refine ⟨site,hit,miss,roomAt miss,?_,no⟩
  have h:=roomAt hit
  rw [crossLen] at h
  exact h

theorem Handover.sent {front:List Code} {o:Out b f}
    (h:Handover C prog recipe.tab sc u meet K x o z)
    (plan:ProbePlan recipe prog pc meet rise q) (pos:front.length=meet+46):
    ∃control B Z name S l,
      o=.step (FieldCPU.state C B (pack control Z front.length)) ∧
      Consult.Track.Sent recipe.tab C u sc x name S control Z (lower b C (pack control Z front.length))
        B z l K prog front ∧
      directory recipe.tab u.n+physical u.n*physical u.n≤Z.ix (header recipe.tab+1) ∧
      control.result=[] ∧ (lower b C (pack control Z front.length)).out=[] ∧
      prog.length≤z ∧ l≤hardMax u:=by
  obtain ⟨control,B,Z,name,S,Q,V,M,D₀,l,last,on,rows,st,disp,copy,history,rt,high,blank,len,lim⟩:=h
  rw [←pos] at last on st disp
  have cap:Small b front.length:=on.dir.cap.down (pos.le.trans (plan.yes.trans len))
  refine ⟨control,B,Z,name,S,l,last,⟨idx_eq cap,⟨Q,V,M,D₀,on⟩,rows,st,disp,copy,history,rt⟩,
    high,blank,?_,len,lim⟩
  rw [disp.out,blank]
  rfl

#print axioms probePlan
#print axioms Handover.sent
end WordAudit.Clock.Agenda.Send
