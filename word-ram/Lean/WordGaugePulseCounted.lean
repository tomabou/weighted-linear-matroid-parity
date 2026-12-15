import WordGaugePulseLoop
import WordTurnNumeric
namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
open _root_.WordAudit.Clock.Cycle (loc)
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

open ContactSeed.Invoice (margin budget uniform finalRoom fixed transcript restart stop highMark atSpool reserveRoom)
open ContactSeed.Returning (Fresh paidTailBound resumeCode ramp)
open WordRAM.Native.Low32.Flat.Main (capFits)
open WordRAM.Native.Consult.Track (sendAt)
open Gift.Restore (highRows highWidth)
open FieldCPU.DonorScan (raiseStart)

theorem High.Fitted.finishAt (a:Recipe .rect (2*k) (4*k+1)) (d:Nat) (ex:Joined.Exits)
    (resume halt alt q dest rise seedPc:Nat) (init middle through back:List Code)
    (A baseHi W n:Nat) {exit₀ alt₀:Nat}
    (hl:0<k) (en:Enabled a.tab sc u c.x) (ph:Phase c ls)
    (done:(after c).debt u=0):
    let f:=campusFront a ex resume halt alt init middle through
    let pc:=f.length
    let K:=WordRenewRoom.cap u W
    let prog:=assembledClock a d ex resume halt alt q dest rise seedPc init middle through back
    High.Fitted a C weights prog sc u lead outlet exit₀ alt₀ pc (successAt a pc) rise q W K
      (High.premium a u.n A) baseHi (High.reserveAt a u) (High.serviceAt a u) (High.bankAt a u) →
    High.Arrival C prog a.tab sc u pc K c.x s m n baseHi →
    m≤46*grand u+2 →
    Small b (margin a d (n+High.space a A u.n) prog.length u.n) →
    ∃o j,Run C (env C u weights) prog s (.finish o) j ∧
      reveal o=(contactAt c).x.harvest.result sc u ∧
      j≤High.time a A u.n+budget a d u.n ∧ u.right (reveal o):=by
  intro f pc K prog fit state mem room
  have z:Small b (n+High.space a A u.n):=room.down (by unfold margin;omega)
  have arrived:ArrivedRelay C weights prog a.tab sc u c s (successAt a pc) K
      (High.time a A u.n) (n+High.space a A u.n):=fit.counted ph state mem hl z
  have last:Enabled a.tab sc u (contactAt c).x:=⟨en.big,en.even,en.legal,en.good,en.reached.each _⟩
  exact Send.finishAt a d ex resume halt alt q dest rise seedPc init middle through back
    hl last done W fit.plan.no arrived.plain room

theorem High.Fitted.passAt (a:Recipe .rect (2*k) (4*k+1)) (d:Nat) (ex:Joined.Exits)
    (resume halt alt q dest rise seedPc:Nat) (init middle through back:List Code)
    (A baseHi W n:Nat) {exit₀ alt₀:Nat}
    (hl:0<k) (en:Enabled a.tab sc u c.x) (ph:Phase c ls)
    (busy:0<(after c).debt u) (ww:W≤(u.n+2)^d)
    (wide:Small b (2*WordRAM.Native.Low32.Flat.Main.offset d u.n)):
    let f:=campusFront a ex resume halt alt init middle through
    let pc:=f.length
    let K:=WordRenewRoom.cap u W
    let prog:=assembledClock a d ex resume halt alt q dest rise seedPc init middle through back
    High.Fitted a C weights prog sc u lead outlet exit₀ alt₀ pc (successAt a pc) rise q W K
      (High.premium a u.n A) baseHi (High.reserveAt a u) (High.serviceAt a u) (High.bankAt a u) →
    High.Arrival C prog a.tab sc u pc K c.x s m n baseHi →
    m≤46*grand u+2 →
    Small b (margin a d (n+High.space a A u.n) prog.length u.n) →
    dest≤prog.length →
    ∃(y:Ctrl F P) (Y:File b) (S':FiveStore.Store F) (i:Nat),
      Run C (env C u weights) prog s (.step (FieldCPU.state C Y (jump y dest))) i ∧
      i≤High.time a A u.n+budget a d u.n ∧
      PortClip.Live a.tab u S' y ∧ Stowed a.tab y c (Alumni.room a.tab u) (Alumni.block a.tab u) ∧
      agrees (post (src c) (contactAt c).x.routes).M (FiveStore.eval S')
        (post (src c) (contactAt c).x.routes).rows (post (src c) (contactAt c).x.routes).cols ∧
      Fresh sc u c Y (highRows u) (highWidth u) K ∧
      CopyMap.History Y.main (after c).book (physical u.n) ∧
      Low32.Chrono.Relay.Table Y.main ∧
      Start prog u (jump y dest) (margin a d (n+High.space a A u.n) prog.length u.n):=by
  intro f pc K prog fit state mem room dst
  have z:Small b (n+High.space a A u.n):=room.down (by unfold margin;omega)
  have arrived:ArrivedRelay C weights prog a.tab sc u c s (successAt a pc) K
      (High.time a A u.n) (n+High.space a A u.n):=fit.counted ph state mem hl z
  have last:Enabled a.tab sc u (contactAt c).x:=⟨en.big,en.even,en.legal,en.good,en.reached.each _⟩
  exact Send.passAtRelay a d ex resume halt alt q dest rise seedPc init middle through back
    hl last busy fit.allow fit.input ww fit.size wide fit.plan.no arrived room dst

#print axioms High.Fitted.finishAt
#print axioms High.Fitted.passAt
end WordAudit.Clock.Agenda.Send
