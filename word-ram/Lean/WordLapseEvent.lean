import WordLapseEpisode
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


variable {ep:Episode sc u x y bill i tx amt ticket} {G:File b}

theorem episode (real:Pairs.Realized sc u x i tx) (en:Enabled tab sc u x)
    (tr:Debit ok D₁ y D₂ bill) (tick:bill.ticks=1)
    (issued:Issued u x bill D₁ D₂ tx) (key:tx.key=some (i,amt)) (src:ok.step=some y):
    ∃ticket,Episode sc u x y bill i tx amt ticket:=by
  obtain ⟨evt,q,old,line,book⟩:=WordAudit.Schur.authentic real en tr tick issued key src
  obtain ⟨_,_,trail,_⟩:=Bind.cleared en tr tick
  have loss:Stamp.Snapshot.loss x bill=some i:=by
    rcases issued.origin with ⟨rfl,_⟩|⟨l,d,rfl,r,won,_,_⟩
    · contradiction
    cases Option.some.inj key
    simpa only [Stamp.Snapshot.loss,r,Nat.one_ne_zero,ite_false] using won
  refine ⟨q,real,evt,old,book,line,loss,?_,trail⟩
  have bound:∀j∈axes x.pre,j<nn:=by
    change ∀j∈x.pre.line.desk.shelf.axes,j<nn
    rw [trail.structural.2.2.2.1];exact (WordOrbit.Packed.high en.legal en.reached).2
  obtain ⟨hot,cold,_⟩:=WordAudit.Schur.planned real evt old bound book
  rw [←lengthBit tr loss]
  have mem:i∈x.book.cs:=real.sites.mem
  have lt:=List.length_pos_of_mem mem
  have len:=List.length_erase_of_mem mem
  cases h:q.result.spent
  · rw [(cold h).order]
    simp only [Stamp.rest,Stamp.next,Option.isSome_none,Bool.false_eq_true,ite_false,decide_eq_false_iff_not]
    omega
  rw [(hot h).order]
  simp only [Stamp.rest,Stamp.next,Option.isSome_some,ite_true,List.length_cons,decide_eq_true_eq]
  omega

theorem Episode.axesBefore (e:Episode sc u x y bill i tx amt ticket):
    axes x.pre=axes x:=e.trail.structural.2.2.2.1

theorem Episode.toPrior (e:Episode sc u x y bill i tx amt ticket)
    (d:Pane.Directory b n D N X x.line name):
    Pane.Directory b n D N X x.pre.line name:=by
  have same:=e.trail.structural.2.2.2.1
  refine ⟨d.lo,d.hi,d.cap,?_,?_,?_,?_⟩
  · intro j hj
    rw [same] at hj
    have l:=d.hdr j hj
    refine ⟨l.base,l.endAt,l.cap,?_,?_,l.label,l.limit⟩
    · rw [e.trail.structural.1];exact l.block
    · rw [rowsEqual e.trail];exact l.row
  · intro j hj absent
    apply d.absent j hj
    unfold Pane.live at *
    rwa [same] at absent
  · rw [same];exact d.ptr
  rw [same];exact d.list

theorem PostFlags.bound (w:PostFlags a C prog u sc x y bill i tx amt ticket ep control X H name S V M p n top m K):
    WordOrbit.Address.Fits x name top:=by
  have same:=ep.axesBefore
  have e (j:Nat) (h:j∈axes x):WordField.live x.pre.line j:=by
    change j∈axes x.pre; rwa [same]
  exact ⟨fun j hj=>w.field.lt j (e j hj),fun j hj l hl=>w.field.inj _ _ (e j hj) (e l hl)⟩

theorem PostFlags.fresh (w:PostFlags a C prog u sc x y bill i tx amt ticket ep control X H name S V M p n top m K):
    get H.main .gram 5 0 9=y.book.cs.length:=w.data.order.count

variable {G₀:File b} {job:PortChart.Job F P} {send₀ end₀:Nat→Nat}
theorem enrolledFinal
    (dock:Dock C prog a.tab job.u sc x control X q H name S Q V M D₀ L U z top m K)
    (clock:Bind.ClockedThin a C prog job sc x y control name send₀ end₀ top m K n p V V' M M' buf Z σ Y)
    (pr:Refilled job.u sc x J name V' M' m A) (keep:Cache H J)
    (signed:Schur.Certified G₀ B (physical job.u.n) x y i (highRows job.u) (highWidth job.u) g₁ paid)
    (old:get B.main .gram 27 31 0=x.book.cs.length)
    (base:TripleTable B V' M' (m+1) (highRows job.u) (highWidth job.u) K)
    (keep13:∀i j,get B.main .gram 13 i j=get J.main .gram 13 i j)
    (keep28:∀i j,get B.main .gram 28 i j=get J.main .gram 28 i j):
    Enrolled a.tab job.u sc x y V' M' m K top B:=by
  have fr:Cache H B:=keep.trans keep13 keep28
  exact enroll dock.res dock.counter clock.old signed fr
    ((keep13 _ _).trans pr.prices.read.origin) clock.focus old base


end Lapse
end High
end WordAudit.Clock.Agenda.Send
