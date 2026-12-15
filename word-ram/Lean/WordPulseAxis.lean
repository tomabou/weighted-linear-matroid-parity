import WordTurnRoles
import WordReleaseFeed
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
def pulseSuffix (activePc:Nat):List Code:=
  [.capture .terms (.reg 1),.execute false Chrono.Tint.Marker.mark,.ordinary (.jump activePc)]

/-- Linear sweep and signed clock keep the current row labels and all ordinary flags except marks. -/
def PulseFrame (h t:Mem b) : Prop:=
  ∀p i j,Small b p→Small b i→Small b j→p≠29→(p≠8∨i<30∨33 < i)→notClock p i j→
    get t .gram p i j=get h .gram p i j
variable {h₀ h₁ h₂:Mem b}
theorem PulseFrame.fix (a:PulseFrame h₀ h₁) (g:Chrono.Frame h₁ h₂ 8 18):
    PulseFrame h₀ h₂:=by
  intro p i j sp si sj x y u
  exact (g.gr p sp i si u.1 j).trans (a p i j sp si sj x y u)

theorem PulseFrame.free (a:PulseFrame h₀ h₁) (sm:Small b 66)
    (p:Nat) (q:p=2∨p=7∨p=14∨p=15) (i j:Nat):
    get h₁ .gram p i j=get h₀ .gram p i j:=by
  have e:=a p _ _ (sm.down (by omega)) (idx b i).isLt (idx b j).isLt (by omega) (by omega)
    (by unfold notClock;omega)
  unfold WordRAM.get at e
  rwa [show idx b (idx b i).val=idx b i from Fin.ext (idx_eq (idx b i).isLt),
    show idx b (idx b j).val=idx b j from Fin.ext (idx_eq (idx b j).isLt)] at e

theorem PulseFrame.eight (a:PulseFrame h₀ h₁) (sm:Small b 66)
    (i:Nat) (q:i≤19) (ne:i≠18) (j:Nat):
    get h₁ .gram 8 i j=get h₀ .gram 8 i j:=by
  have e:=a 8 i _ (sm.down (by decide)) (sm.down (by omega)) (idx b j).isLt
    (by decide) (by omega) (by unfold notClock;omega)
  unfold WordRAM.get at e
  rwa [show idx b (idx b j).val=idx b j from Fin.ext (idx_eq (idx b j).isLt)] at e

theorem PulseFrame.archive (a:PulseFrame H.main B.main) (sm:Small b 66):
    ArchiveFrame H B:=by
  intro j hj i
  have e:=a 13 _ j (sm.down (by decide)) (idx b i).isLt (sm.down (by omega)) (by decide)
    (by omega) (by unfold notClock;omega)
  unfold WordRAM.get at e
  rwa [show idx b (idx b i).val=idx b i from Fin.ext (idx_eq (idx b i).isLt)] at e

theorem PulseFrame.flags (a:PulseFrame h₀ h₁) (sm:Small b 66) (v:Flags h₀ N x.line.desk):
    Flags h₁ N x.line.desk:=by
  have p:=a.eight sm
  refine ⟨fun i mi=>(p 0 (by decide) (by decide) _).trans (v.rows i mi),
    ⟨?_,?_,v.active.room⟩,?_,Consult.Track.Flow.liftRole v.role (fun j _ _=>p j (by omega) (by omega))⟩
  · intro i mi;rw [p 4 (by decide) (by decide)];exact v.active.toTable i mi
  · intro i mi;unfold Relay.parent Relay.key;rw [p 4 (by decide) (by decide)]
    exact v.active.valid i mi
  intro i mi;unfold Entry.view;rw [p 19 (by decide) (by decide)];exact v.gate i mi

theorem rightShelf {z t:Frontline F P} {xs:List Nat} {a:Books P}
    (p:Sweeper.Pass sc u a z xs t):t.desk.shelf.N=z.desk.shelf.N:=by
  induction p with
  | stop=>rfl
  | more v _ ih=>rw [ih];cases v <;>rfl

variable {v₀:ParityPrice.Lex P}

theorem flagsBump (p:Sweeper.Pass sc u x.book x.line (Sweeper.order x.line) x.pre.line)
    (a:Flags h₁ N x.line.desk):Flags h₁ N (x.pre.shift v₀).line.desk:=by
  have p₁:=p.structural.1
  have p₂:=p.structural.2.2.2.1
  change Flags _ _ (x.pre.line.desk.bump v₀)
  have prev:Flags h₁ N x.pre.line.desk:=by
    refine ⟨?_,by rw [p₁];exact a.active,by rw [p₁];exact a.gate,?_⟩
    · intro i m;rw [number,p₁,p₂];exact a.rows i m
    obtain ⟨v,b,t⟩:=a.role
    exact ⟨v,b,by rw [p₁,p₂];exact t⟩
  obtain ⟨v,b,t⟩:=prev.role
  exact ⟨prev.rows,⟨prev.active.toTable,prev.active.valid,prev.active.room⟩,prev.gate,⟨v,b,t⟩⟩

theorem labelsBump
    (root:Rooted tab sc u x V M m H)
    (ledger:Bias.Account.Ledger H sc u x V M (digits u) m [])
    (en:Enabled tab sc u x)
    (tr:Debit ok D₁ (x.pre.shift v₀) D₂ bill)
    (tick:bill.ticks=1)
    (a:PulseFrame H.main B.main)
    (sm:Small b 66) (sn:Small b (physical u.n)) (ext:Intact V M m V' M'):
    Rooted tab sc u (x.pre.shift v₀) V' M' (m+1) B ∧
    Bias.Account.Ledger B sc u (x.pre.shift v₀) V' M' (digits u) (m+1) []:=by
  obtain ⟨_,_,p,_⟩:=Bind.cleared en tr tick
  have bound:=(WordOrbit.Packed.high en.legal en.reached).2
  have same:axes (x.pre.shift v₀)=axes x:=p.structural.2.2.2.1
  have rawSame (i:Nat):raw (x.pre.shift v₀).line i=raw x.line i:=by
    change raw x.pre.line i=_
    unfold WordOrbit.raw;rw [p.structural.1,p.structural.2.1]
  have posSame (i:Nat):role (x.pre.shift v₀) i=role x i:=by
    change x.pre.line.desk.s.g.role i=_;rw [p.structural.1]
  have prior:∀i∈axes (x.pre.shift v₀),i∈axes x:=by rw [same];exact fun _ l=>l
  have log:=ledger.frame (D:=B) ok (Nat.le_succ m) ext
    (fun i mi j hj=>a 13 (i+1) j (sm.down (by decide)) (sn.down (bound i mi)) (sm.down (by omega))
      (by decide) (by omega) (by unfold notClock;omega))
  constructor
  · obtain ⟨z,buf,base,e,st,bank,pos,fix,arch⟩:=root.move (a.archive sm) ext (Nat.le_succ m)
    refine ⟨z,buf,base,e,st.advanceStep tr,bank,pos,⟨⟨fix.1.fixed,?_,?_⟩,?_,?_⟩,arch⟩
    · intro i mi sl
      rw [rawSame] at sl
      rw [Bias.rawKeep tr (prior i mi) mi sl];exact fix.1.raw _ (prior i mi) sl
    · intro i mi sl key mk eq
      rw [rawSame] at sl
      rw [Bias.rawKeep tr (prior i mi) mi sl];exact fix.1.group _ (prior i mi) sl key mk eq
    · intro i mi sl;rw [rawSame] at sl;exact fix.2.1 i (prior i mi) sl
    intro i mi sl;rw [rawSame] at sl;exact fix.2.2 i (prior i mi) sl
  constructor
  · intro i plus rest
    rw [posSame] at plus
    have r:Raw.offset (x.pre.shift v₀) i=Raw.offset x i:=Bias.senderKeep tr plus
    rw [r];exact log.send i plus rest
  intro key mk
  have t:Reopen.tip x.book key∈axes (x.pre.shift v₀):=by rw [same];exact (Bias.tipIdle ok mk).1
  have e:Reopen.tip (x.pre.shift v₀).book key=Reopen.tip x.book key:=rfl
  rw [e,Bias.tipKeep tr mk t];exact log.price key mk

#print axioms labelsBump
end High
end WordAudit.Clock.Agenda.Send
