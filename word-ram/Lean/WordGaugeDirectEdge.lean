import WordGaugeDirectPlan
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



open WordOrbit WordRelative.Source WordAudit
open PortChart.Exit.Chronicle
open ParityGuard
variable {c:PortChart.Exit.RoundState.Rotor.Cursor sc u} {ls:List (Invoice F P)}
  {s:Machine b f} {advanceCost:Invoice F P → Nat}

open Low32.Chrono.Tint.Alumni (src)
open Low32.Chrono.Tint.Alumni
open ParityRectRun (jump)
open Consult.Track (sendAt)
open FieldCPU.DonorScan (raiseStart)
open WordSize (maxPrice)
open Gift.Restore (ceiling)
set_option maxRecDepth 10000
set_option maxHeartbeats 1900000

theorem Allow.triple (a:Allow b tab u W K):Linear.RoomFor b 3 1 K (highWidth u) 1 1:=by
  have r:=a.pair
  refine ⟨r.digit.down (by decide),r.coef,r.scalar,r.divisor,r.square,a.max.down (by omega),
    r.slot,r.digit,r.bulk,⟨a.wide.digitSum.down ?_,a.wide.gramSum.down ?_,a.wide.quadSum.down ?_⟩⟩
  all_goals omega

def Arrived (C:Codec F f) (weights:Ix b→Word b) (prog:List Code)
    (tab:TensorBlocks.Table) (sc:Scalars P) (u:ParityCode.Input F P)
    (c:PortChart.Exit.RoundState.Rotor.Cursor sc u) (s:Machine b f)
    (meet K time space:Nat):Prop :=
  ∃o j z,Run C (env C u weights) prog s o j ∧
    Handover C prog tab sc u meet K (contactAt c).x o z ∧ j≤time ∧ z≤space

variable {time space:Nat}
theorem phaseDone (a:Recipe .rect (2*k) (4*k+1)) (d:Nat) (ex:Joined.Exits)
    (resume halt alt q dest rise seedPc:Nat) (init middle through back:List Code)
    (head:Small b (header a.tab+5)) (done:(after c).debt u=0):
    let f:=campusFront a ex resume halt alt init middle through
    let pc:=f.length
    let front:=Consult.Track.crossed a.tab (f++block a pc rise seedPc) q
    let prog:=assembledClock a d ex resume halt alt q dest rise seedPc init middle through back
    rise≤prog.length →
    Arrived C weights prog a.tab sc u c s (successAt a pc) K time space →
    Small b (ceiling a.tab u front space (hardMax u)+14400*(u.n*u.n)+35) →
    ∃o j,Run C (env C u weights) prog s (.finish o) j ∧
      reveal o=(src c).result sc u ∧
      j≤time+(Gift.Restore.allowance u (hardMax u)+22400*(u.n*u.n)+22) ∧
      u.right (reveal o):=by
  intro f pc front prog no landed budget
  obtain ⟨o,j,z,run,h,g,bound⟩:=landed
  have plan:=probePlan a d ex resume halt alt q dest rise seedPc init middle through back no
  obtain ⟨_,_,_,_,_,e,pre,tail⟩:=onClock a d ex resume halt alt q dest rise seedPc init middle through back
  obtain ⟨control,B,Z,name,S,l,eq,visit,high,empty,blank,len,lim⟩:=h.sent (front:=front) plan e
  rw [eq] at run
  have up:Gift.Restore.allowance u l≤Gift.Restore.allowance u (hardMax u):=by
    unfold Gift.Restore.allowance
    omega
  have mono:ceiling a.tab u front z l≤ceiling a.tab u front space (hardMax u):=by
    unfold ceiling
    omega
  obtain ⟨out,t,fin,answer,fee,right⟩:=
    visit.terminal weights tail blank (budget.down (by omega)) head done
  exact ⟨out,j+t,run.append fin,answer,Nat.add_le_add g (fee.trans (by omega)),right⟩

theorem phaseBusy (a:Recipe .rect (2*k) (4*k+1)) (d:Nat) (ex:Joined.Exits)
    (resume halt alt q dest rise seedPc:Nat) (init middle through back:List Code)
    (allow:Allow b a.tab u W K) (wt:WordSize.Axis.Integers sc u W)
    (limit:grand u*(maxPrice u W+maxPrice u W)≤K)
    (head:Small b (header a.tab+5)) (busy:0<(after c).debt u):
    let f:=campusFront a ex resume halt alt init middle through
    let pc:=f.length
    let front:=Consult.Track.crossed a.tab (f++block a pc rise seedPc) q
    let prog:=assembledClock a d ex resume halt alt q dest rise seedPc init middle through back
    rise≤prog.length →
    Arrived C weights prog a.tab sc u c s (successAt a pc) K time space →
    let fuel:=ceiling a.tab u front space (hardMax u)+8484*u.n+154+Flag.charge a.tab c+rebaseFee a.tab u.n
    Small b fuel →
    ∃(B A₀:File b) (Y:Ctrl F P) (i:Nat) (name:Nat→Nat) (L₀:Nat→Nat→Int),
      Run C (env C u weights) prog s (.step (FieldCPU.state C B (jump Y (sendAt a.tab front).length))) i ∧
      i≤time+(Gift.Restore.allowance u (hardMax u)+350000*(grand u*grand u*highWidth u)+Signals.cap c+
        Flag.charge a.tab c+(rebaseFee a.tab u.n+11)) ∧
      Start prog u (jump Y (sendAt a.tab front).length) fuel ∧
      PortClip.Live a.tab u (FiveStore.initial (src c).front.desk.shelf.M) Y ∧
      HighAt a.tab u Y ∧
      directory a.tab u.n+physical u.n*physical u.n+physical u.n*physical u.n≤Y.index (header a.tab+1) ∧
      Pocket a.tab c Y B name L₀ (highRows u) (highWidth u) K ∧
      Chrono.Index A₀.main (physical u.n) (src c).ledger ∧
      ContactSeed.CopyMap.History A₀.main (src c).ledger (physical u.n) ∧
      (∀i j,get B.main .gram 7 i j=get A₀.main .gram 7 i j) ∧
      (∀i<physical u.n,get B.main .gram 7 (physical u.n+1) i=
        ((src c).ledger.copied (src c).front.desk.vacant i:Int)+1):=by
  intro f pc front prog no landed fuel budget
  obtain ⟨o,j,z,run,h,g,bound⟩:=landed
  have plan:=probePlan a d ex resume halt alt q dest rise seedPc init middle through back no
  obtain ⟨_,_,_,_,_,e,pre,tail⟩:=onClock a d ex resume halt alt q dest rise seedPc init middle through back
  obtain ⟨control,B,Z,name,S,l,eq,visit,high,empty,blank,len,lim⟩:=h.sent (front:=front) plan e
  rw [eq] at run
  have up:Gift.Restore.allowance u l≤Gift.Restore.allowance u (hardMax u):=by
    unfold Gift.Restore.allowance
    omega
  have mono:ceiling a.tab u front z l≤ceiling a.tab u front space (hardMax u):=by
    unfold ceiling
    omega
  have le:ceiling a.tab u front z l+8484*u.n+154+Flag.charge a.tab c+rebaseFee a.tab u.n≤fuel:=by
    unfold fuel
    omega
  obtain ⟨J,y,t,r,v,L₀,fin,fee,mask,comp,st,live,hi,lift,post⟩:=
    visit.rebase weights pre len (allow.wide.digitSum.down (by decide)) (budget.down le) head
      busy wt limit high allow.triple
  refine ⟨J,B,y,j+(t+r+v),name,L₀,run.append fin,Nat.add_le_add g ?_,raiseStart st le,
    live,hi,Nat.le_trans (Nat.add_le_add_right high _) lift,post⟩
  exact Nat.add_le_add (Nat.add_le_add (fee.trans (by omega)) mask) comp

#print axioms phaseDone
#print axioms phaseBusy
end WordAudit.Clock.Agenda.Send

