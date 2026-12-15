import WordGrowLapseBank
import WordAuditBindMaster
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

open WordAudit.Anchor.Primer (Master)
open WordAudit.Pairs (Realized)
open WordOrbit.Raw (Stable LowBank)
variable {z₀:Sheet F P} {arr:Nat→Nat→Int} {base₀:Nat} {tx:WordAudit.Tick F P}

theorem master
    (r:Remaining tab u sc x name S X H n top Q V M D₀ m K L U)
    (real:Realized sc u x i tx)
    (trail:Sweeper.Pass sc u x.book x.line (Sweeper.order x.line) x.pre.line)
    (ref:Refilled u sc x J name V' M' m A)
    (entry:Ready sc u z₀) (low:LowBank sc (grand u) z₀.book arr)
    (stable:Stable z₀.book x)
    (bank:Centers.Bank sc u z₀ V' M' (digits u) (m+1) base₀)
    (pin:get J.main .gram 13 0 3=base₀)
    (table:TripleTable J V' M' (m+1) (highRows u) (highWidth u) K)
    (room:Small b (m+7000*(nn+1))):
    Master sc u z₀ x arr i tx J name top (highRows u) (highWidth u) nn base₀ (m+1) V':=by
  have en:=r.post.en
  have ok:=en.reached.authorized.1
  have same:axes x.pre=axes x:=trail.structural.2.2.2.1
  have age:WordOrbit.Address.Fits x name top:=⟨r.post.model.lt,fun i hi j hj=>r.post.model.inj i j hi hj⟩
  have valid:¬Sealed x.line x.book i:=by
    intro sealed₀
    apply Sealed.notFalling _ real.sites.pay
    unfold Sealed
    rw [trail.structural.1,trail.structural.2.1]
    exact sealed₀
  have old: i∈z₀.book.cs:=(stable.1 i real.sites.mem valid).1
  have ax:(z₀.book.link i).1∈axes z₀:=
    List.mem_append_left _ (WordAudit.Schur.links entry.state.mounted.st old).1
  have less:base₀+(z₀.book.link i).1<m+1:=(bank.anchor _ ax).1.live
  have act:Chrono.Present J.main nn (axes x):=by rw [←same];exact ref.active
  have mem (l:Nat) (h:l∈axes x):l∈axes x.pre:=by rwa [same]
  have si:=WordAudit.sizes en.legal
  obtain ⟨pos,_,fit,sq⟩:=WordAudit.blockDims si.1
  have ub:=Nat.le_mul_of_pos_right (WordAudit.blockWidth (grand u)) pos
  have safe:WordRAM.Room b 2 1 16 (highWidth u):=by
    constructor <;> apply room.down
    · omega
    all_goals unfold highWidth gramMax;omega
  have cap:Small b (2*nn):=room.down (by omega)
  exact ⟨real,same,ok,age,r.post.small,cap,by omega,
    fun j h=>((WordOrbit.Stamp.capacity en.legal en.reached).2 _ h).1,ref.aim,ref.tabs,ref.routes,
    ref.flags.rows,ref.flags.gate,
    ⟨act,fun l p=>(ref.aim.decode l (mem _ p)).fwd,fun l p=>ref.aim.live l (mem _ p),
      fun l p=>ref.aim.dest l (mem _ p),age.inj,pin,room.down (by omega),cap⟩,
    entry,low,stable,valid,Salary.Gather.order fit,Virtual.Feed.validDigits u,⟨M',bank⟩,
    ref.dims.first,ref.dims.next,room.down (by omega),table.aux,pos,fit,table.norm,safe⟩

#print axioms master
end Lapse
end High
end WordAudit.Clock.Agenda.Send
