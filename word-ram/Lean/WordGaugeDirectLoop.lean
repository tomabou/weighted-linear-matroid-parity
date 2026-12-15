import WordGaugeDirectRated
import WordGaugeDirectRoom
import WordGaugeDirectEdge
import WordWakeAccount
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

open Consult.Track.Flow.Fuse.Stage (wordCap divisor)
open PortChart.Exit.Reopen.Gauge.Device (required)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open WordRAM.Native.Low32.Chrono.Tint.Alumni
open ParityRectRun (jump)
open _root_.WordRAM.Native.Bias.Account
open StencilClipSpec (agrees)
open WordRAM.Native.Consult.Track (sendAt sendBase)
open WordGlobalWidth (bits)
set_option maxRecDepth 15000
set_option maxHeartbeats 6000000

variable {lead:List Code} {outlet:Joined.Exits} {alt quiet₂ size cold:Nat}

def gross (a:Recipe .rect (2*k) (4*k+1)) (u:ParityCode.Input F P)
    (ls:List (Invoice F P)) (tax:Invoice F P→Nat) := fixedFees a u+(ls.map tax).sum
def reserveAt (a:Recipe .rect (2*k) (4*k+1)) (u:ParityCode.Input F P)
    (ls:List (Invoice F P)) (tax:Invoice F P→Nat) (n:Nat):=
  n+(gross a u ls tax+32*grand u*wordCap a u.n)

theorem Fitted.arrived
    (a:Fitted recipe C weights prog sc u lead outlet exit alt pc meet rise q W K advanceCost)
    (ph:Phase c ls) (state:Arrival C prog recipe.tab sc u pc K c.x s m n)
    (mem:m≤46*grand u+2) (room:Small b (reserveAt recipe u ls advanceCost n)):
    Enabled recipe.tab sc u (contactAt c).x ∧
    Arrived C weights prog recipe.tab sc u c s meet K
      (gross recipe u ls advanceCost) (reserveAt recipe u ls advanceCost n):=by
  have en:Enabled recipe.tab sc u c.x:=by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,on,_,_⟩:=state
    exact on.en.en
  have last:Enabled recipe.tab sc u (contactAt c).x:=by
    obtain ⟨D,E,bs,ts,_,chain⟩:=ph.trace
    suffices ∀{x y:Sheet F P} {D E:PortLedger.Record} {ok:Ready sc u x} {bs ts ls},
      Chain ok D y E bs ts ls → Enabled recipe.tab sc u x → Enabled recipe.tab sc u y by
      exact this chain en
    intro x y D E ok bs ts ls path prev
    induction path with
    | stop=>exact prev
    | cons step _ _ _ _ _ _ ih=>exact ih (prev.move step)
  obtain ⟨due,addr⟩:=totals recipe ph en.legal advanceCost
  have fee:=Nat.add_le_add_left addr n
  obtain ⟨o,j,z,run,handover,paid,r⟩:=a.phase ph state mem (room.down fee)
  exact ⟨last,o,j,z,run,handover,paid.trans due,r.trans fee⟩
#print axioms Fitted.arrived


open ContactSeed.Invoice (margin budget uniform finalRoom fixed transcript restart stop highMark atSpool reserveRoom)
open ContactSeed.Returning (Fresh paidTailBound resumeCode ramp)
open WordRAM.Native.Low32.Flat.Main (capFits)
open WordRAM.Native.Consult.Track (sendAt)
open Gift.Restore (highRows highWidth)
open FieldCPU.DonorScan (raiseStart)
variable {time addr : Nat}
theorem finishAt (a:Recipe .rect (2*k) (4*k+1)) (d:Nat) (ex:Joined.Exits)
    (resume halt alt q dest rise seedPc:Nat) (init middle through back:List Code)
    (hl:0<k)
    (en:Enabled a.tab sc u (contactAt c).x) (done:(after c).debt u=0)
    (W:Nat):
    let f:=campusFront a ex resume halt alt init middle through
    let pc:=f.length
    let K:=WordRenewRoom.cap u W
    let prog:=assembledClock a d ex resume halt alt q dest rise seedPc init middle through back
    rise≤prog.length →
    Arrived C weights prog a.tab sc u c s (successAt a pc) K time addr →
    Small b (margin a d addr prog.length u.n) →
    ∃o j,Run C (env C u weights) prog s (.finish o) j ∧
      reveal o=(contactAt c).x.harvest.result sc u ∧
      j≤time+budget a d u.n ∧ u.right (reveal o):=by
  intro f pc K prog no arrived room
  let front:=Consult.Track.crossed a.tab (f++block a pc rise seedPc) q
  have sites:=onClock a d ex resume halt alt q dest rise seedPc init middle through back
  have site:∃suffix,prog=Gift.Restore.visit a.tab front suffix:=sites.2.2.2.2.2.2.2
  obtain ⟨sp,head⟩:=finalRoom hl en.legal site room
  obtain ⟨o,j,fin,answer,fee,right⟩:=phaseDone a d ex resume halt alt q dest rise seedPc
    init middle through back head done no arrived sp
  exact ⟨o,j,fin,answer,fee.trans (Nat.add_le_add_left (stop a en.legal d) _),right⟩

theorem passAt (a:Recipe .rect (2*k) (4*k+1)) (d:Nat) (ex:Joined.Exits)
    (resume halt alt q dest rise seedPc:Nat) (init middle through back:List Code)
    (hl:0<k)
    (en:Enabled a.tab sc u (contactAt c).x) (busy:0<(after c).debt u)
    (allow:Allow b a.tab u W (WordRenewRoom.cap u W)) (wt:WordSize.Axis.Integers sc u W)
    (ww:W≤(u.n+2)^d)
    (costs:Rise.Room b (highWidth u) (WordRenewRoom.cap u W) (highRows u) (hardMax u) (Rise.priceAt u))
    (wide:Small b (2*WordRAM.Native.Low32.Flat.Main.offset d u.n)):
    let f:=campusFront a ex resume halt alt init middle through
    let pc:=f.length
    let K:=WordRenewRoom.cap u W
    let prog:=assembledClock a d ex resume halt alt q dest rise seedPc init middle through back
    rise≤prog.length →
    Arrived C weights prog a.tab sc u c s (successAt a pc) K time addr →
    Small b (margin a d addr prog.length u.n) →
    dest≤prog.length →
    ∃(y:Ctrl F P) (Y:File b) (S':FiveStore.Store F) (i:Nat),
      Run C (env C u weights) prog s (.step (FieldCPU.state C Y (jump y dest))) i ∧
      i≤time+budget a d u.n ∧
      PortClip.Live a.tab u S' y ∧ Stowed a.tab y c (Alumni.room a.tab u) (Alumni.block a.tab u) ∧
      agrees (post (src c) (contactAt c).x.routes).M (FiveStore.eval S')
        (post (src c) (contactAt c).x.routes).rows (post (src c) (contactAt c).x.routes).cols ∧
      Fresh sc u c Y (highRows u) (highWidth u) K ∧
      CopyMap.History Y.main (after c).book (physical u.n) ∧
      Start prog u (jump y dest) (margin a d addr prog.length u.n):=by
  intro f pc K prog no arrived room destOK
  let front:=Consult.Track.crossed a.tab (f++block a pc rise seedPc) q
  have sites:=onClock a d ex resume halt alt q dest rise seedPc init middle through back
  have site:∃suffix,prog=Gift.Restore.visit a.tab front suffix:=sites.2.2.2.2.2.2.2
  have way:prog=ramp a d (sendBase a.tab front) (resumeCode dest) back:=sites.1
  have h:=ContactSeed.Invoice.fixed (a:=a) (front:=front) (prog:=prog) (z:=addr) (dest:=dest) (d:=d) (back:=back) hl en busy site way room
  obtain ⟨B,A₀,y,i,name,L₀,run,fee,st,live,hi,_,pocket,old,hist,same,copy⟩:=
    phaseBusy a d ex resume halt alt q dest rise seedPc init middle through back
      allow wt (WordRenewRoom.sufficient en.legal W).2 h.headerOK busy no arrived h.fuelOK
  have start:=raiseStart st h.start
  let u₀:=atSpool a d addr prog.length u.n
  let u₁:=reserveRoom a d addr prog.length u.n
  have start₁:Start (ramp a d (sendBase a.tab front) (resumeCode dest) back) u
      (jump y (sendAt a.tab front).length) (highMark a d addr prog.length u.n):=by
    rw [←way];exact start
  have prog₀:(ramp a d (sendBase a.tab front) (resumeCode dest) back).length≤u₀:=by
    rw [←way];exact h.fit
  obtain ⟨y',Y,S',j,r,t,r₀,r₁,run₁,layouts,deck,newFee,paid,lv,stowed,ag,valid,fresh,rackFee,start₂⟩:=
    paidTailBound (d:=d) (n:=highMark a d addr prog.length u.n) a C weights
      (sendAt a.tab front) back dest en busy (WordRelative.Source.cycle c).1.restart.contact
      wt costs.toRoom pocket live hi old hist same copy u₀ u₁ (required a) 0 (divisor a u.n) ww
      h.deckBudget h.deckHigh h.expand h.endOK h.budgetOK h.room wide h.peakOK (Nat.le_refl _) h.rect
      h.length prog₀ h.layout start₁
  change Run _ _ (ramp a d (sendBase a.tab front) (resumeCode dest) back) _ _ _ at run₁
  rw [←way] at run₁
  refine ⟨y',Y,S',_,run.append run₁,ContactSeed.Invoice.restart en busy d newFee rackFee fee layouts deck paid,lv,
    stowed,ag,valid,fresh,?_⟩
  have quote:=transcript hl en busy d addr prog.length rackFee
  have wid:prog.length≤margin a d addr prog.length u.n:=by unfold margin;omega
  have lt:(ramp a d (sendBase a.tab front) (resumeCode dest) back).length≤margin a d addr prog.length u.n:=by
    rw [←way];exact wid
  have sup:=max_le (destOK.trans wid) (max_le lt quote)
  have s' := raiseStart start₂ sup
  change Start (ramp a d (sendBase a.tab front) (resumeCode dest) back) u (jump y' dest) (margin a d addr prog.length u.n) at s'
  rw [←way] at s'
  exact s'
#print axioms finishAt
#print axioms passAt
end WordAudit.Clock.Agenda.Send
