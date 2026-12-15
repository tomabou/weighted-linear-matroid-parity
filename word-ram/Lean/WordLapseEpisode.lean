import WordLapseFields
import WordLapsePrep
import WordReleaseCut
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

open WordAudit.Schur (parent plan wayPoint)
variable {ticket:PortChart.Exit.Pocket F P} {amt:ParityPrice.Lex P} {tx:WordAudit.Tick F P}
local notation "P₀" => parent x.pre.line x.book i

structure Episode (sc:Scalars P) (u:ParityCode.Input F P) (x y:Sheet F P) (bill:Bill) (i:Nat)
    (tx:WordAudit.Tick F P) (amt:ParityPrice.Lex P) (ticket:PortChart.Exit.Pocket F P) : Prop where
  real:Pairs.Realized sc u x i tx
  event:RoundState.Trigger real.pre.state amt
  old:RoundState.Release real.pre.state x.pre.log amt x.pre.stamp (x.pre.stamp+1) i ticket
  book:y.book=ticket.result.book
  line:y.line=ticket.result.front
  loss:Stamp.Snapshot.loss x bill=some i
  spent:Stamp.added x bill=ticket.result.spent
  trail:Sweeper.Pass sc u x.book x.line (Sweeper.order x.line) x.pre.line

structure PostFlags (a:Recipe .rect (2*k) (4*k+1)) (C:Codec F f) (prog:List Code)
    (u:ParityCode.Input F P) (sc:Scalars P) (x y:Sheet F P) (bill:Bill) (i:Nat)
    (tx:WordAudit.Tick F P) (amt:ParityPrice.Lex P) (ticket:PortChart.Exit.Pocket F P)
    (ep:Episode sc u x y bill i tx amt ticket)
    (control:Ctrl F P) (X:RollCode.Tape F) (H:File b) (name:Nat→Nat)
    (S:FiveStore.Store F) (V:Store) (M:Nat→Int) (p n top m K:Nat) : Prop where
  boot:Start prog u (pack control X p) n
  blank:control.result=[]
  cell:Buffer a.tab S (physical u.n) (FiveBound.width u.n) (directory a.tab u.n) X
  high:(directory a.tab u.n)+(physical u.n)*(physical u.n)≤X.ix ((header a.tab)+1)
  dir:Pane.Directory b n (directory a.tab u.n) (physical u.n) X x.line name
  field:WordField.Model x.pre.line name top S
  atlas:Shelf.Atlas (lower b C (pack control X p)) (directory a.tab u.n) (physical u.n) (grand u)
  vault:Seal.kept (directory a.tab u.n) (physical u.n) u X
  data:Enrolled a.tab u sc x y V M m K top H
  saved:WordAudit.Schur.Scratch.Saved H.main x i (parent x.pre.line x.book i) (wayPoint ep.real amt).2 (wayPoint ep.real amt).1
  alias₀:WordAudit.Schur.Scratch.Alias H.main x.pre.line name
  side:get H.main .gram 8 14 (parent x.pre.line x.book i)=if (parent x.pre.line x.book i)∈(plan ep.real amt).desk.shelf.rows then 0 else 1

end Lapse
end High
end WordAudit.Clock.Agenda.Send
