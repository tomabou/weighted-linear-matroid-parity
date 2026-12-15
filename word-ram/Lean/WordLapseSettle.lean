import WordLapseFields
import WordReleaseLift
import WordAfterCutDry
import WordGrowRosterFinal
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
set_option maxHeartbeats 2200000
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

open WordAudit.Schur (ReadFrame)

open WordRAM.Native.Low32.Salary.Roster.Journal (Placed)
open Bias.Pay.Cycle (ArchiveFrame)
open Centers (Intact)
open WordClockMin (role)
open WordRAM.FieldCPU.Repair.Reseat (notClock)
variable {bill:Bill} {β₁:ParityPrice.Lex P}
variable {h₀ h₁ h₂:Mem b} {v₀:ParityPrice.Lex P}


namespace Lapse
open Consult.Track.Flow (turnBase)
open Grid (quietFee)
open FiveBound (width)
variable {A₀:Nat} {inv:Invoice F P} {a:Recipe .rect (2*k) (4*k+1)}
local notation "nn" => physical (ParityCode.Input.n u)

open Grid (quietCeiling)
variable {v₂ j₁ n₁:Nat} {b₁:File b}

open Consult.Track.Flow.Fuse 
open Consult.Track.Flow.Fuse.Stage (roomBound roomPrice)
local notation "DD" => directory a.tab u.n
local notation "HH" => header a.tab
local notation "WW" => FiveBound.width u.n
def dispatch (N:Nat):=Roster.maxFee N+Pane.AfterCut.Roll.charge N
theorem restoreRoom (legal:u.Legal) (n:Nat):
    Pane.AfterCut.Roll.room (Roster.maxRoom n nn) nn≤n+dispatch nn ∧
    dispatch nn≤margin*(u.n*width u.n*logUnit u.n):=by
  have hn:0<u.n:=Nat.le_trans legal.1 legal.2.1
  have hw:=FiveBound.width_pos hn
  have hl:0<logUnit u.n:=by unfold logUnit;omega
  have h:=(growth legal).2.2
  let d:=u.n*width u.n*logUnit u.n
  have hu:u.n≤d:=(Nat.le_mul_of_pos_right _ hw).trans (Nat.le_mul_of_pos_right _ hl)
  have hv:u.n*logUnit u.n≤d:=Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hw)
  have ha:=Nat.mul_le_mul_right (physical u.n) h
  have hb:=Nat.mul_le_mul_left (Chrono.Tint.load Pane.AfterCut.atAxis) hu
  rw [show 8*logUnit u.n*physical u.n=512*(u.n*logUnit u.n) by unfold physical;ring] at ha
  constructor
  · rw [Pane.AfterCut.Roll.linearRoom]
    unfold Roster.maxRoom Roster.room Roster.Score.charge Roster.cursorFee Roster.copyFee dispatch Roster.maxFee
    omega
  · change _≤margin*d
    have t:=Pane.AfterCut.Roll.invoice nn
    rw [Nat.mul_add,Nat.mul_comm nn 1500,Nat.mul_left_comm nn 65,Nat.mul_comm nn _] at t
    unfold dispatch Roster.maxFee margin
    rw [Nat.add_mul 100000000,Nat.mul_assoc 1000]
    unfold physical at *
    omega

theorem reserves (a:Recipe .rect (2*k) (4*k+1)) (legal:u.Legal) :
    Wire.budget a u.n + dispatch nn + Wire.budget a u.n ≤ allowance a u.n factor:=by
  have h:=(restoreRoom legal 0).2
  unfold Wire.budget allowance factor
  rw [Nat.add_mul (2*Wire.factor),Nat.mul_assoc 2 Wire.factor]
  omega

def queuePc (a:Recipe .rect (2*k) (4*k+1)) (p:Nat):=p+Wire.cutLen a
def mapPc (a:Recipe .rect (2*k) (4*k+1)) (p:Nat):=queuePc a p+277
def growPc (a:Recipe .rect (2*k) (4*k+1)) (p:Nat):=mapPc a p+Pane.AfterCut.Roll.length a.tab
def resumePc (a:Recipe .rect (2*k) (4*k+1)) (p:Nat):=growPc a p+Wire.liftLen a

def settle (a:Recipe .rect (2*k) (4*k+1)) (p pc:Nat):List Code:=
  Wire.cutAt a p (queuePc a p) ++ (Roster.rosterMaxAt a.tab (queuePc a p) ++
    (Pane.AfterCut.Roll.program a.tab (mapPc a p) ++
      (Wire.liftAt a (growPc a p) (resumePc a p) ++ autoAt (resumePc a p) pc)))

def settleLen (a:Recipe .rect (2*k) (4*k+1)):=Wire.cutLen a+(277+(Pane.AfterCut.Roll.length a.tab+(Wire.liftLen a+195)))
theorem settleSpan (a:Recipe .rect (2*k) (4*k+1)) (p pc:Nat):(settle a p pc).length=settleLen a:=by
  simp only [settle,List.length_append,Wire.cutSpan,Roster.rosterMaxLen,Pane.AfterCut.Roll.programLen,
    Wire.liftSpan,autoLen,settleLen]

open Stage.Layout (Region)
structure Segments (a:Recipe .rect (2*k) (4*k+1)) (prog:List Code) (p pc n:Nat):Prop where
  cut:Region prog p (Wire.cutAt a p (queuePc a p))
  roster:At (queuePc a p) (Roster.rosterMaxAt a.tab (queuePc a p)) prog
  map:At (mapPc a p) (Pane.AfterCut.Roll.program a.tab (mapPc a p)) prog
  grow:Region prog (growPc a p) (Wire.liftAt a (growPc a p) (resumePc a p))
  resume:At (resumePc a p) (autoAt (resumePc a p) pc) prog
  endAt:resumePc a p+195≤n

theorem segments (loc:At p (settle a p pc) prog) (fits:prog.length≤n):
    Segments a prog p pc n:=by
  unfold settle at loc
  obtain ⟨c,g⟩:=loc.split (Wire.cutSpan ..)
  obtain ⟨r,g⟩:=g.split (Roster.rosterMaxLen ..)
  obtain ⟨m,g⟩:=g.split (Pane.AfterCut.Roll.programLen ..)
  obtain ⟨g,e⟩:=g.split (Wire.liftSpan ..)
  refine ⟨regionOf c,r,m,regionOf g,e,?_⟩
  have low:=(regionOf e).high fits
  rw [autoLen] at low;exact low


end Lapse
end High
end WordAudit.Clock.Agenda.Send
