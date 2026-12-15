import WordGrowCarry
import WordGrowIssued
import WordLapseCharge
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
variable {job:PortChart.Job F P} {send₀ end₀:Nat→Nat} {tx:WordAudit.Tick F P}
local notation "nn₁" => physical job.u.n
local notation "dd₁" => directory a.tab job.u.n
local notation "key₀" => index σ 30
local notation "state₀" => Bind.noted σ Y
local notation "begin₀" => Bind.carryKey σ (p+3)
local notation "step₀" => Bind.carryKey σ (p+4)
open WordAudit.Anchor
local notation "hh₁" => header a.tab
local notation "unit₁" => Primer.bill nn₁ (grand job.u) (highRows job.u) (highWidth job.u) tx.children.length
local notation "fast₁" => fast job.u tx.children.length

def fastAt (h p:Nat):List Code:=stamp++Primer.line h (p+1)
theorem fastLen (h p:Nat):(fastAt h p).length=1+Primer.width h:=by
  rw [fastAt,List.length_append,Primer.lineSize];rfl

theorem passStamp (legal:u.Legal):250≤2*(trade u+1):=by
  have sz:=WordAudit.sizes legal
  have good:1≤highRows u:=by
    have cover:grand u≤highRows u*highWidth u:=(WordAudit.blockDims sz.1).2.2.1
    by_contra h
    rw [show highRows u=0 by omega, Nat.zero_mul] at cover
    omega
  have plus:=Nat.le_mul_of_pos_left (4+nn*(32+3)+3) good
  unfold trade;omega

theorem fastLine
    (I:InputROM b f)
    (dock:Dock C prog a.tab job.u sc x control X q H name S Q V M D₀ L U z top m K)
    (quiet:Quiet a.tab sc job.u x name H G A V M L U m K)
    {go:Ready sc job.u x} (tr:Debit go D₁ y D₂ bill) (tick:bill.ticks=1)
    (clock:Bind.ClockedThin a C prog job sc x y control name send₀ end₀ top m K n p V V' M M' buf Z σ Y)
    (fr:Pocket.Protected H.main h₀)
    (noted:∀i j l,Small b i→Small b j→Small b l→notClock i j l→get Y.main .gram i j l=get h₀ .gram i j l)
    (track:Tracked job.u x D₁) (issue:Issued job.u x bill D₁ D₂ tx) (key:tx.key=some (key₀,β₁))
    (real:Realized sc job.u x key₀ tx)
    (pr:Bind.Primed C control a.tab dd₁ nn₁ job.u Z n key₀ begin₀)
    (hdr:job.header=hh₁)
    (site:At (p+3) (fastAt hh₁ (p+3)) prog) (endAt:p+4+Primer.width hh₁≤n)
    (safe:Small b (n+2*(trade job.u+1)+fast₁))
    (sm:Small b (m+7000*(nn₁+1))):
    ∃τ J J₀ j args n',Run C I prog ⟨begin₀,state₀⟩ (.step ⟨τ,J⟩) j ∧
      j≤2*(trade job.u+1)+fast₁ ∧ n≤n' ∧ n'≤n+2*(trade job.u+1)+fast₁ ∧
      τ.pc.val=p+4+Primer.width hh₁ ∧
      Arena.Shown C control a.tab nn₁ dd₁ Z τ n' ∧ OnHeader τ Z dd₁ nn₁ ∧
      Shelf.Atlas τ dd₁ nn₁ (grand job.u) ∧ index τ 19=nn₁ ∧ index τ 26=dd₁+60*nn₁ ∧
      Primer.Posted sc job.u x key₀ tx J₀ J name nn₁ (m+1) (highRows job.u) (highWidth job.u) K V' M' ∧
      Cache H J ∧ Refilled job.u sc x J name V' M' m args ∧
      (∀i<m+1,get J.main .digit 0 i 0=M' i) ∧
      (∀i,Small b i→(dd₁+11*nn₁ ≤ i∧i<dd₁+16*nn₁∨dd₁+63*nn₁ ≤ i∧i<dd₁+64*nn₁)→index τ i=Z.ix i) ∧
      τ.out=[]:=by
  unfold fastAt at site
  obtain ⟨left,right⟩:=site.split (n:=1) rfl
  have cap:Small b n:=safe.down (by omega)
  obtain ⟨J₀,j₀,_,z₀,arr,base₀,first,fee₀,start,ready,atlas,_,_,table,master₀,frame,dims⟩:=
    carry I dock quiet tr tick clock fr noted real pr left (cap.down (by omega)) sm
  have en:=dock.res.post.en
  obtain ⟨ok₁,_,_,_,_,live⟩:=en.reached.authorized
  have len:(axes x).length≤6*grand job.u:=(ok₁.state.bounded live).2
  have steps:(axes x).length=2*(grand job.u+x.book.cs.length):=
    PortChart.Exit.RoundState.countAxes ok₁.state.mounted.st ok₁.state.even
  have sizes:=WordAudit.sizes job.legal
  have count:x.book.cs.length≤nn₁:=by omega
  have low:40<hh₁:=by unfold StencilPort.header RollRowRoute.fence RollRowRoute.bank RollRoute.base;omega
  have hd:hh₁≤dd₁:=by unfold directory;omega
  have high:dd₁+64*nn₁≤Z.ix (hh₁+1):=by
    have m:=FieldCPU.Trie.overlay job hdr
    change dd₁+96*nn₁≤FieldCPU.Trie.floorSpace job at m
    exact (show dd₁+64*nn₁≤_ by exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide:64≤96)) _).trans (m.trans clock.hdr)
  have small:unit₁≤fast₁:=primerBound job.legal tx.children.length
  obtain ⟨τ,J,q,path,fee,loc,shown,on,atlas₁,dim,ptr,post,fixed⟩:=
    Primer.issuedFull C I right (cap.down endAt) start master₀ track tr issue key count len
      clock.dir ready clock.cell atlas low hd high table.size clock.boot.prog (safe.down (by omega))
  obtain ⟨cache,args,ref⟩:=loaded dock quiet tr tick clock fr noted frame dims post.kept
  refine ⟨τ,J,J₀,_,args,_,first.append path,
    Nat.add_le_add (fee₀.trans (passStamp job.legal)) (fee.trans small),Nat.le_add_right _ _,
    ?_,loc,shown,on,atlas₁,dim,ptr,post,cache,ref,?_,?_,?_⟩
  · omega
  · intro i hi
    unfold WordRAM.get
    rw [post.kept.others _ (by decide)]
    exact table.main _ hi
  · intro i si guard
    rcases guard with h|h
    · exact on i h.1 h.2
    rw [fixed i si h.1 h.2,Bind.preserveKey _ _ (si.down (by omega)) si (by omega)]
    exact Bind.inTape clock.boot cap si clock.lower
  rw [shown.out,dock.blank]
  rfl

#print axioms fastLine
end Lapse
end High
end WordAudit.Clock.Agenda.Send
