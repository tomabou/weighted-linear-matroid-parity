import WordGrowTogether
import WordTurnCover
import WordAuditBindLoadedThin
import WordPulseReceipt
namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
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

open Consult.Track (Names unpack unpackedWeak)
open Consult.Track.Flow (Directed arc routedWeak)
open Consult.Track.Flow.Grow (Across)
open Consult.Track.Flow.Fuse.Counter (Numbers)
open Low32.Salary.Roster.Journal.Meter (Supply Accounts)
open Low32.Salary.Roster.Journal.Meter.Large (fetchTag)
open WordOrbit WordRelative.Source WordAudit
open PortChart.Exit.Chronicle
open ParityGuard
variable {front:List Code} {ex:FieldCPU.Joined.Exits} {alt p₁ q:Nat}
variable {y last:Sheet F P} {s:Machine b f}

open Consult.Track.Flow (Woke Hot awakenAt wakeAt wakeLen awakeFee returnToLoop wakeSwap)
open RollCode (setI)
open Bias.Pay.Cycle (refreshFee addRows)
variable {D₁ E₅:PortLedger.Record} {ok:Ready sc u x}

open Consult.Track.Flow.Fuse.Stage (flushUnit guardPrice flatPrice unitCap wordCap fees)
open WordRelative (Safe)
open WordOrbit.Address (charge)
open Bias.Pay.Cycle (closeCount)
variable {c:PortChart.Exit.RoundState.Rotor.Cursor sc u} {ls:List (Invoice F P)}
  {now:Sheet F P} {ready:Ready sc u y} {D₂:PortLedger.Record}
  {bs:List Bill} {ts:List (WordAudit.Tick F P)} {card:Invoice F P} {cap:Nat}
  {extra:Invoice F P → Nat} {t:Machine b f} {v v₁:Nat}


open WordBootAuxCPU (jumpAt)
variable {buf:FiveStore.Store F} {newName:Nat→Nat} {V':Store} {M':Nat→Int}
  {limit newTop l:Nat}

namespace High
variable {baseHi reserve service:Nat} {bank:Sheet F P→Nat}

open Consult.Track.Flow (target Directed motionWeak cannotFuse PreparedWeak projectionWeak
  rankToMove resumeRankWeak turnPaid turnSmall turnBase turnAt turnLen turnToLoop Inside
  renew menu rotateFee)
open Portal.Track (fullProgram)
variable {newPc afterPc:Nat} {back:List Code}
set_option maxHeartbeats 2100000
namespace Grid
variable {a:Recipe .rect (2*k) (4*k+1)} {rate:Nat} {inv:Invoice F P}
open WordAudit.Sweep
open Consult.Track.Flow.Fuse.Stage.Warm (sizeOfBook)

def quietFee (a:Recipe .rect (2*k) (4*k+1)) (u:ParityCode.Input F P)
    (x y:Sheet F P) (rate:Nat) (inv:Invoice F P):Nat:=
  netFee a u x y (premium a u.n rate inv-dispatch a u.n)

def quietBound (a:Recipe .rect (2*k) (4*k+1)) (u:ParityCode.Input F P)
    (x y:Sheet F P) (rate:Nat) (inv:Invoice F P):Nat:=
  netFee a u x y (premium a u.n rate inv)+(serviceAt a u+bankAt a u x-bankAt a u y)

def quietCeiling (a:Recipe .rect (2*k) (4*k+1)) (u:ParityCode.Input F P)
    (x:Sheet F P) (z:Nat):Nat:=
  z+Seed.work (physical u.n)+x.line.width*StencilShearOne.fee a.tab (width u.n)+
    Bind.headroom a u (highRows u) (highWidth u)

theorem level (a:Recipe .rect (2*k) (4*k+1)) (x y:Sheet F P)
    (rate:Nat) (inv:Invoice F P) (legal:u.Legal):
    turnBase u.n≤quietFee a u x y rate inv ∧
    dispatch a u.n+quietFee a u x y rate inv≤netFee a u x y (premium a u.n rate inv) ∧
    quietFee a u x y rate inv≤quietBound a u x y rate inv:=by
  have:=premiumAt a legal rate inv
  unfold quietBound quietFee netFee
  omega

theorem hotFee (a:Recipe .rect (2*k) (4*k+1)) (x y:Sheet F P)
    (rate:Nat) (inv:Invoice F P) (legal:u.Legal):
    netFee a u x y (turnBase u.n+2*(trade u+1)+
      (rate*(u.n*width u.n*logUnit u.n)+(rate+1)*unitCap a u.n)*eventSlots inv)≤
       quietFee a u x y (51200+rate) inv:=by
  have:=hotAt a legal rate inv
  unfold quietFee netFee
  omega

theorem qlevel (a:Recipe .rect (2*k) (4*k+1)) (z:Nat) (ok:Ready sc u x)
    (track:Tracked u x D₁) (legal:u.Legal):
    z≤quietCeiling a u x z ∧ quietCeiling a u x z≤z+reserveAt a u:=by
  obtain ⟨_,active⟩:=track
  have h:x.line.width≤6*grand u:=(ok.state.bounded active).2
  have t:=(WordAudit.sizes legal).2.1
  have e:=Nat.mul_le_mul_right (StencilShearOne.fee a.tab (width u.n))
    (show x.line.width≤physical u.n by omega)
  dsimp only [quietCeiling,reserveAt,Seed.work]
  omega

theorem qsmall (ok:Ready sc u x) (track:Tracked u x D₁) (legal:u.Legal)
    (sm:Small b (z+quietBound a u x y rate inv+wordCap a u.n+reserveAt a u)):
    Small b (z+reserveAt a u) ∧
    Small b (quietCeiling a u x z+quietFee a u x y rate inv+wordCap a u.n):=by
  have l:=(qlevel a z ok track legal).2
  have e:=(level a x y rate inv legal).2.2
  exact ⟨sm.down (by omega),sm.down (by omega)⟩

variable {j₀ e₀:Nat}
theorem paidPrefix
    (run:Run C I prog s (.step t) (1+(j₀+h)+j))
    (cost:j₀≤Seed.total a.tab (width u.n) (physical u.n)+420)
    (svc:h+bankAt a u y≤bankAt a u x+serviceAt a u)
    (ten:j≤10) (legal:u.Legal)
    (child:FinishAt a C I prog sc u pc K y D₁ D₂ t z v limit (quietFee a u x y rate inv)
      baseHi (reserveAt a u)):
    FinishAt a C I prog sc u pc K y D₁ D₂ s z v limit (quietBound a u x y rate inv)
      baseHi (reserveAt a u):=by
  obtain ⟨out,c,l,n',w',q,live,lim,add,bill⟩:=child
  have le:1+j₀+j≤dispatch a u.n:=by
    change 1+j₀+j≤1+Seed.total a.tab (width u.n) (physical u.n)+420+10
    omega
  have e:=(level a x y rate inv legal).2.1
  refine ⟨out,_,l,n',w',run.append q,live,lim,?_,?_⟩ <;> unfold quietBound <;> omega

theorem pulseCredit (a:Recipe .rect (2*k) (4*k+1)) (rate:Nat)
    (inv:Invoice F P) (y:Sheet F P) (en:Enabled a.tab sc u x)
    (nondec:reward D₁≤reward D₂) (v:Nat) :
    43+79*physical u.n+409*x.book.cs.length+1+v*flushUnit a u.n+reward D₁*guardPrice a u.n≤
      quietFee a u x y rate inv+v*flushUnit a u.n+reward D₂*guardPrice a u.n:=by
  have c:=(level a x y rate inv en.legal).1
  have e:=sizeOfBook en
  have d:=Nat.mul_le_mul_right (guardPrice a u.n) nondec
  unfold turnBase at c
  omega

#print axioms paidPrefix
#print axioms hotFee
#print axioms pulseCredit
end Grid
end High
end WordAudit.Clock.Agenda.Send
