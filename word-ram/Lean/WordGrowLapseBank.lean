import WordLapsePrep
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

open WordAudit.Sweep
open WordAudit.Pairs.Build (Aim)
open WordAudit.Schur (Continuation)
open Chrono.Relay.Wing (SavedDims)
variable {G:File b}

theorem bankAt
    (r:Remaining tab u sc x name S X H n top Q V M D₀ m K L U)
    (cc:Cache H J) (ext:Intact V M m V' M') (sm:Small b 66):
    ∃z buf base,Ready sc u z ∧ WordOrbit.Raw.LowBank sc (grand u) z.book buf ∧
      WordOrbit.Raw.Stable z.book x ∧ Centers.Bank sc u z V' M' (digits u) (m+1) base ∧
      get J.main .gram 13 0 3=base:=by
  have en:=r.post.en
  have bound (i:Nat) (mi:i∈axes x):name i<nn:=(r.post.model.lt i mi).trans_le r.post.small
  have s₀:Standing H sc u x V M m Q.origin:=⟨r.hist.prior,r.hist.focus,r.hist.ledger⟩
  have cur:=Virtual.Feed.actualCurrent (H:=H) en r.flags r.active r.mark
  obtain ⟨_,_,arg,_,_,slots,credit⟩:=Virtual.Feed.fromLedger en s₀
    (Virtual.Feed.validDigits u) cur r.flags.role bound r.decoded
  exact ⟨_,_,arg.base,credit.entry,credit.bank,credit.stable,credit.assembled.fixed.keep ext (Nat.le_succ _),
    (cc.1 0 3 small_zero (sm.down (by decide)) (by decide)).trans slots.fixed⟩

variable {G₀:File b} {job:PortChart.Job F P} {send₀ end₀:Nat→Nat}
theorem loadedBank
    (dock:Dock C prog a.tab job.u sc x control X q H name S Q V M D₀ L U z top m K)
    (quiet:Quiet a.tab sc job.u x name H G A V M L U m K)
    {go:Ready sc job.u x} (tr:Debit go D₁ y D₂ bill) (tick:bill.ticks=1)
    (clock:Bind.ClockedThin a C prog job sc x y control name send₀ end₀ top m K n p V V' M M' buf Z σ Y)
    (fr:Pocket.Protected H.main h₀)
    (noted:∀i j l,Small b i→Small b j→Small b l→notClock i j l→get Y.main .gram i j l=get h₀ .gram i j l)
    (st:Chrono.Frame (Bind.noted σ Y).main G₀.main 29 0)
    (dim:SavedDims G₀.main (highRows job.u) (highWidth job.u) (m+1))
    (after:Nest.Kept G₀.main J.main):
    Cache H J ∧ (∃arg,Refilled job.u sc x J name V' M' m arg) ∧
      ∃z buf base,Ready sc job.u z ∧ WordOrbit.Raw.LowBank sc (grand job.u) z.book buf ∧
      WordOrbit.Raw.Stable z.book x ∧ Centers.Bank sc job.u z V' M' (digits job.u) (m+1) base ∧
      get J.main .gram 13 0 3=base:=by
  obtain ⟨cache,ref⟩:=loaded dock quiet tr tick clock fr noted st dim after
  exact ⟨cache,ref,bankAt dock.res cache clock.old quiet.constants.space⟩

#print axioms bankAt
#print axioms loadedBank
end Lapse
end High
end WordAudit.Clock.Agenda.Send
