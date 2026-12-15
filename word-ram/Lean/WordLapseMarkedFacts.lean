import WordLapseEvent
import WordLapseSettle
import WordReleaseGrow
import WordReleaseRoster
import WordAuditRoomPaid
import WordGaugePulseRise
import WordGrowQuietInstall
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



theorem raisedDirectory (r:Pane.Directory b n D N X x.line name)
    (le:n≤n₁) (cap:Small b n₁):Pane.Directory b n₁ D N X x.line name:=by
  refine ⟨r.lo,r.hi.trans le,cap,?_,r.absent,r.ptr,r.list⟩
  intro j hj
  have h:=r.hdr j hj
  exact ⟨h.base,h.endAt.trans le,h.cap,h.block,h.row,h.label,h.limit.trans le⟩

theorem Episode.sizing (ep:Episode sc u x y bill i tx amt ticket)
    (en:Enabled a.tab sc u x) (tr:Debit ok D₁ y D₂ bill) (track:Tracked u x D₁)
    (alloc:WordOrbit.Address.Room u D₁ top) (cap:Small b (nn*nn))
    (aim:Pairs.Build.Aim H.main x.pre.line name nn):
    Small b (x.pre.log.offset+grand u) ∧
    (∀j∈tx.children,Small b (x.pre.log.offset+(grand u+j)+1)) ∧
    (∀j∈x.book.cs,j<nn) ∧ x.pre.line.desk.shelf.axes.length≤32*u.n ∧
    (∀j∈x.line.desk.shelf.axes,j<nn∧name j<nn) ∧ x.line.desk.shelf.axes.length≤nn ∧
    get H.main .gram 8 14 P₀=(if P₀∈x.pre.line.desk.shelf.rows then 0 else 1):=by
  obtain ⟨_,_,nx,_,sx,_,ids,_⟩:=ep.limits tr en track alloc
  have lim:x.pre.log.offset+(grand u+nn)≤nn*nn:=by
    have eq:x.pre.log.desk=x.pre.line.desk:=rfl
    rw [BoardCalendar.Log.offset,eq,ep.trail.structural.2.2.2.1,ep.trail.structural.1]
    exact WordAudit.Room.capacity en.legal en.reached
  refine ⟨cap.down (by omega),?_,ids,?_,?_,nx,?_⟩
  · intro j hj
    rw [ep.real.children] at hj
    have lt:=ids _ (List.mem_reverse.mp (List.mem_filter.mp hj).1)
    exact cap.down (by omega)
  · rw [ep.trail.structural.2.2.2.1]
    have size:x.line.desk.shelf.axes.length≤6*grand u:=(ok.state.bounded track.choose_spec).2
    have gt:= (WordAudit.sizes en.legal).2.1
    unfold physical at gt;omega
  · intro j hj
    exact ⟨sx j hj,aim.dest j (by rw [ep.trail.structural.2.2.2.1];exact hj)⟩
  let st:=ep.real.pre.state.mounted.st
  have mem: P₀∈x.pre.line.desk.shelf.axes:=(ForestLine.Executable.Shelf.places st.armed.ready.live.sparse
    (Schur.survived st ep.real.sites.mem ep.real.sites.pay ep.real.pre.state.mounted.stock.cab).1).1
  rw [(aim.decode _ mem).row,Decode.side];split <;> rfl

theorem physicalBudget {pad d:Nat} (legal:u.Legal) (bound:W≤(u.n+2)^d)
    (base:Small pad 5000) (lift:WordGlobalWidth.bits pad d u.n≤b):
    let K:=WordRenewRoom.cap u W
    3*WordSize.maxPrice u W≤K ∧ Linear.RoomFor b 2 1 K (highWidth u) 1 1 ∧
    Small b (3*K) ∧ WordRAM.Room b 3 1 16 (highWidth u) ∧
    Bias.Account.Rise.Room b (highWidth u) K (highRows u) (hardMax u) (Bias.Account.Rise.priceAt u):=by
  obtain ⟨h₂,h₃⟩:=WordRenewRoom.physical legal bound base
  have r:=WordGlobalWidth.room_up h₃ lift
  refine ⟨?_,WordGlobalWidth.room_up h₂ lift,by simpa only [Nat.one_mul] using r.primary,r.sums,
    WordBootComputedArm.allocatedRise legal bound base lift⟩
  exact Nat.mul_le_mul_right _ (by have:= (WordAudit.sizes legal).1;omega)

#print axioms Episode.sizing
#print axioms physicalBudget
end Lapse
end High
end WordAudit.Clock.Agenda.Send
