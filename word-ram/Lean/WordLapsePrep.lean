import WordLapseBank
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

/-- The clock and release preprocessing both touch the principal scratch
file.  The persistent lanes deliberately exclude those scratch cells. -/
def Still (h a:Mem b):Prop:=
  ∀i,Small b i→i≠8→i≠29→∀j k,get a .gram i j k=get h .gram i j k

def Fixed (h a:Mem b):Prop:=
  ∀i,i≤19→∀j,get a .gram 8 i j=get h .gram 8 i j

theorem kept (sm:Small b 66) (st:Chrono.Frame B.main G.main 29 0) (after:Nest.Kept G.main J.main):
    Still B.main J.main ∧ Fixed B.main J.main:=by
  constructor
  · intro i si ne n j k
    have e:=(after.block i si _ (idx b j).isLt (.inl ne) k).trans
      (st.gr i si _ (idx b j).isLt (.inl n) k)
    unfold WordRAM.get at e
    rwa [show idx b (idx b j).val=idx b j from Fin.ext (idx_eq (idx b j).isLt)] at e
  intro i mi j
  exact (after.block 8 (sm.down (by decide)) i (sm.down (by omega)) (by unfold Nest.safe;omega) _).trans
    (st.gr _ (sm.down (by decide)) _ (sm.down (by omega)) (.inl (by decide)) _)

theorem rowsEqual {z t:Frontline F P} {xs:List Nat} {a:Books P}
    (p:Sweeper.Pass sc u a z xs t):t.desk.shelf.rows=z.desk.shelf.rows:=by
  induction p with
  | stop=>rfl
  | more v _ ih=>rw [ih];cases v <;>rfl

theorem transfer
    (r:Remaining tab u sc x name S X H n top Q V M D₀ m K L U)
    (hist:CopyMap.History H.main x.book nn) (rts:Chrono.Record.Data H.main nn x)
    (surf:WordAudit.Foreign.Weave.Surface H.main nn x name)
    (tr:Debit ok D₁ y D₂ bill) (tick:bill.ticks=1)
    (fresh:PulseFrame H.main B.main) (ext:Intact V M m V' M')
    (origin:get B.main .gram 13 0 1=m) (sm:Small b 66)
    (rest:Still B.main J.main) (pins:Fixed B.main J.main)
    (dims:SavedDims J.main (highRows u) (highWidth u) (m+1)):
    Cache H J ∧ ∃arg,Refilled u sc x J name V' M' m arg:=by
  have sn:Small b nn:=r.post.dir.cap.down (by have:=r.post.dir.hi;omega)
  have en:=r.post.en
  have lim:=(WordOrbit.Packed.high en.legal en.reached).2
  obtain ⟨_,_,p,_⟩:=Bind.cleared en tr tick
  have h₁:=p.structural.1
  have h₂:=p.structural.2.2.2.1
  have live:axes x.pre=axes x:=h₂
  have bound (i:Nat) (mi:i∈axes x):name i<nn:=(r.post.model.lt i mi).trans_le r.post.small
  have s₀:Standing H sc u x V M m Q.origin:=⟨r.hist.prior,r.hist.focus,r.hist.ledger⟩
  have cur:=Virtual.Feed.actualCurrent (H:=H) en r.flags r.active r.mark
  obtain ⟨_,_,arg,_,_,slots,credit⟩:=Virtual.Feed.fromLedger en s₀
    (Virtual.Feed.validDigits u) cur r.flags.role bound r.decoded
  have cc:Cache H J:=(Cache.ofPulse (H:=H) (B:=B) fresh sm).trans
    (rest 13 (sm.down (by decide)) (by decide) (by decide))
    (rest 28 (sm.down (by decide)) (by decide) (by decide))
  have pa:=cc.2
  have tk:=r.hist.photo
  have prev (i:Nat) (hi:i<nn) (j:Nat) (hj:j≤2):=
    cc.1 (i+1) j (sn.down hi) (sm.down (by omega)) (by omega)
  have orig:get J.main .gram 13 0 1=m:=(rest 13 (sm.down (by decide)) (by decide) (by decide) _ _).trans origin
  have cont:Continuation sc u x J.main nn V' M' (digits u) m arg:=
    ⟨Schur.oldPrices slots credit ok h₁ (fun i hi=>prev i hi 2 (by decide)) orig ext,
      fun i pl=>ext.label (Nat.le_succ _) (credit.sender _ pl).1,
      fun i pl=>by
        have mi:=ok.state.mounted.st.armed.ready.live.live pl
        exact (prev i (lim i mi) 1 (by decide)).trans (slots.send i mi pl).2,
      ⟨⟨fun i a=>(pa _ _).trans (tk.plus i a),fun i a=>(pa _ _).trans (tk.idle i a),
        fun i a=>(pa _ _).trans (tk.mark i a),fun i a j e g=>(pa _ _).trans (tk.prev i a j e g)⟩,
        fun i a=>(pa _ _).trans (tk.present i a)⟩⟩
  have keep (i:Nat) (h:i=2∨i=7∨i=14∨i=15) (j k:Nat):=
    (rest i (sm.down (by omega)) (by omega) (by omega) j k).trans (fresh.free sm i h j k)
  have c (i:Nat) (hi:i≤19) (v:i≠18) (j:Nat):=(pins i hi j).trans (fresh.eight sm i hi v j)
  have base:=r.flags
  have a:Flags J.main nn x.line.desk:=by
    refine ⟨fun i mi=>(c 0 (by decide) (by decide) _).trans (base.rows i mi),
      ⟨?_,?_,base.active.room⟩,?_,Consult.Track.Flow.liftRole base.role (fun j _ _=>c j (by omega) (by omega))⟩
    · intro i mi;rw [c 4 (by decide) (by decide)];exact base.active.toTable i mi
    · intro i mi;unfold Relay.parent Relay.key;rw [c 4 (by decide) (by decide)]
      exact base.active.valid i mi
    intro i mi;unfold Entry.view;rw [c 19 (by decide) (by decide)];exact base.gate i mi
  have prevFlags:Flags J.main nn x.pre.line.desk:=by
    refine ⟨?_,by rw [h₁];exact a.active,by rw [h₁];exact a.gate,?_⟩
    · intro i l;rw [number,h₁,h₂];exact a.rows i l
    obtain ⟨v,b,t⟩:=a.role
    exact ⟨v,b,by rw [h₁,h₂];exact t⟩
  have e₀:=(rest 5 (sm.down (by decide)) (by decide) (by decide) 0 9).trans
    (fresh 5 0 9 (sm.down (by decide)) small_zero (sm.down (by decide)) (by decide) (by decide)
      (by unfold notClock;decide))
  have mt:=surf.ledger.tabs ok lim surf.keys
  have po:=r.post.bank.ordered
  refine ⟨cc,arg,⟨sn,sm,by rw [h₂];exact lim,by rw [h₂];exact bound,?_⟩,prevFlags,
    ⟨⟨fun _ i=>(keep 2 (by decide) _ _).trans (mt.all.first _ i),
      fun _ i=>(keep 2 (by decide) _ _).trans (mt.all.last _ i),
      fun _ i _ j=>(keep 7 (by decide) _ _).trans (mt.all.bits _ i _ j)⟩,
      mt.sides,e₀.trans mt.count,fun i j e=>(keep 14 (by decide) _ _).trans (mt.key i j e)⟩,
    ⟨fun i e=>(keep 14 (by decide) _ _).trans (po.left i e),
      fun i e=>(keep 14 (by decide) _ _).trans (po.right i e),
      fun i e=>(keep 14 (by decide) _ _).trans (po.keys i e),e₀.trans po.count⟩,
    ⟨fun i mi=>(keep 2 (by decide) _ _).trans (hist.left i mi),
      fun i mi=>(keep 2 (by decide) _ _).trans (hist.right i mi),hist.bound⟩,?_,
    fun i mi j mj=>(keep 15 (by decide) _ _).trans (rts i mi j mj),cont,dims⟩
  · intro i hi
    have t:=r.decoded i (by rw [h₂] at hi;exact hi)
    refine ⟨(c 12 (by decide) (by decide) _).trans t.inv,(c 13 (by decide) (by decide) _).trans t.fwd,?_⟩
    rw [c 14 (by decide) (by decide),t.row]
    unfold Decode.side
    rw [rowsEqual p]
  rw [live]
  exact fun i mi=>(c 3 (by decide) (by decide) _).trans (r.active i mi)


variable {G₀:File b} {job:PortChart.Job F P} {send₀ end₀:Nat→Nat}
theorem loaded
    (dock:Dock C prog a.tab job.u sc x control X q H name S Q V M D₀ L U z top m K)
    (quiet:Quiet a.tab sc job.u x name H G A V M L U m K)
    {go:Ready sc job.u x} (tr:Debit go D₁ y D₂ bill) (tick:bill.ticks=1)
    (clock:Bind.ClockedThin a C prog job sc x y control name send₀ end₀ top m K n p V V' M M' buf Z σ Y)
    (fr:Pocket.Protected H.main h₀)
    (noted:∀i j l,Small b i→Small b j→Small b l→notClock i j l→get Y.main .gram i j l=get h₀ .gram i j l)
    (st:Chrono.Frame (Bind.noted σ Y).main G₀.main 29 0)
    (dim:SavedDims G₀.main (highRows job.u) (highWidth job.u) (m+1))
    (after:Nest.Kept G₀.main J.main):
    Cache H J ∧ ∃arg,Refilled job.u sc x J name V' M' m arg:=by
  have fresh:PulseFrame H.main (Bind.noted σ Y).main:=by
    intro i j l si sj sl ne band flag
    exact (noted i j l si sj sl flag).trans (fr.gr _ si _ sj ne band _)
  have sm:=quiet.constants.space
  have e:=quiet.surf
  rw [quiet.names] at e
  obtain ⟨rest,pins⟩:=kept sm st after
  have eq:=after.block 29 (sm.down (by decide)) 0 small_zero (.inl (by decide))
  exact transfer dock.res dock.history dock.routes e tr tick fresh clock.old clock.source sm rest pins
    ⟨(eq _).trans dim.first,(eq _).trans dim.next,(eq _).trans dim.last⟩

theorem enrollAt
    (dock:Dock C prog a.tab job.u sc x control X q H name S Q V M D₀ L U z top m K)
    (clock:Bind.ClockedThin a C prog job sc x y control name send₀ end₀ top m K n p V V' M M' buf Z σ Y)
    (pr:Refilled job.u sc x J name V' M' m A) (keep:Cache H J)
    (signed:Schur.Certified G₀ B (physical job.u.n) x y i (highRows job.u) (highWidth job.u) g₁ paid)
    (old:get B.main .gram 27 31 0=x.book.cs.length)
    (base:TripleTable B V' M' (m+1) (highRows job.u) (highWidth job.u) K)
    (pres:∀p,p=13∨p=28→∀i j,get G₀.main .gram p i j=get J.main .gram p i j):
    Enrolled a.tab job.u sc x y V' M' m K top B:=by
  have sm:=signed.const.space
  have hold (p:Nat) (l:p=13∨p=28) (i j:Nat):get B.main .gram p i j=get J.main .gram p i j:=
    (signed.rest _ (sm.down (by omega)) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) i j).trans (pres _ l i j)
  have fr:Cache H B:=keep.trans (hold 13 (by decide)) (hold 28 (by decide))
  exact enroll dock.res dock.counter clock.old signed fr
    ((hold 13 (by decide) _ _).trans pr.prices.read.origin) clock.focus old base

#print axioms loaded
#print axioms enrollAt

end Lapse
end High
end WordAudit.Clock.Agenda.Send
