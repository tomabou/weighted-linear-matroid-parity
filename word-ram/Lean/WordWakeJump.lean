import WordWakeAccount
import WordGrowRoute
namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
open Cycle (loc)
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

theorem Dock.steady
    (a:Dock C prog tab u sc x control X p H name S Q V M D₀ L U n top m K)
    (high:X.ix (header tab+1)≤Z.ix (header tab+1))
    (keep:∀i,directory tab u.n+16*physical u.n≤i→i<X.ix (header tab+1)→ Z.ix i=X.ix i):
    directory tab u.n+physical u.n*physical u.n≤Z.ix (header tab+1) ∧
    Seal.kept (directory tab u.n) (physical u.n) u Z ∧
    Shelf.Atlas (lower b C (pack control Z pc)) (directory tab u.n) (physical u.n) (grand u):=by
  have bound:=a.space
  have N:64≤physical u.n:=by
    have h:=a.res.post.en.big
    have l:=a.res.post.en.legal.2.1
    unfold physical
    omega
  have room:=Nat.mul_le_mul_right (physical u.n) N
  refine ⟨bound.trans high,⟨(keep _ ?_ ?_).trans a.res.post.archive.1,
    (keep _ ?_ ?_).trans a.res.post.archive.2⟩,a.atlas.keep ?_⟩
  · unfold Seal.slot;omega
  · unfold Seal.slot;omega
  · unfold Seal.slot;omega
  · unfold Seal.slot;omega
  intro z lo hi
  have e:=Shelf.layout (D₀:=directory tab u.n) a.atlas.okay a.atlas.small
  unfold Shelf.rbuf Shelf.lbuf Shelf.mark at e
  have sz:Small b z:=a.atlas.room.down (by omega)
  unfold Shelf.cells at lo
  change (idx b (Z.ix (idx b z).val)).val=(idx b (X.ix (idx b z).val)).val
  rw [idx_eq sz,keep _ (by omega) (by omega)]

theorem Dock.seated
    (a:Dock C prog tab u sc x control X p H name S Q V M D₀ L U n top m K)
    (high:X.ix (header tab+1)≤Z.ix (header tab+1))
    (keep:∀i,directory tab u.n+16*physical u.n≤i→i<X.ix (header tab+1)→ Z.ix i=X.ix i)
    (hot:Hot tab u sc y V' M' l K newTop d B)
    (start:Start prog u (pack control Z g) z)
    (fits:prog.length≤z) (dest:pc≤z)
    (data:Buffer tab buf (physical u.n) (FiveBound.width u.n) (directory tab u.n) Z)
    (model:WordField.Model y.line newName newTop buf)
    (dir:Pane.Directory b z (directory tab u.n) (physical u.n) Z y.line newName)
    (en:Enabled tab sc u y)
    (tr:Tracked u y D₂)
    (alloc:WordOrbit.Address.Room u D₂ newTop):
    LiveAt C prog tab sc u pc K y D₂ (FieldCPU.state C B (pack control Z pc))
      l z (FiveStore.width buf):=by
  obtain ⟨space,archive,atlas⟩:=a.steady (pc:=pc) high keep
  have size:=WordOrbit.Address.Room.bound alloc tr
  have bounds:=WordAudit.sizes en.legal
  have h:Start prog u (pack control Z pc) z:=
    ⟨⟨dest,start.moves.2⟩,start.prog,start.rows,start.pairs,start.columns⟩
  exact ⟨control,B,Z,newName,buf,donor B.main d,V',M',labelAtRow B.main 0,newTop,rfl,
    ⟨⟨en,dir,model,by omega,archive,a.res.post.narrow.trans high,hot.low,hot.flags.rows,hot.flags.active⟩,
      hot.ready,hot.flags,hot.marks,hot.live,hot.root,data,h,a.blank,fits,space,atlas,
      hot.hist,hot.routes⟩,hot.nums,alloc,rfl⟩

theorem jumpPaid 
    (loc:prog.getD p (.ordinary .abort)=.ordinary (.jump pc)) (sm:Small b p)
    (run:Run C I prog s (.step (FieldCPU.state C B (pack control Z p))) j)
    (live:LiveAt C prog recipe.tab sc u pc K y D₂ (FieldCPU.state C B (pack control Z pc)) l z v₁)
    (labels:l≤limit)
    (addr:z≤n+cap+wordCap recipe u.n)
    (fee:j+1+v₁*flushUnit recipe u.n+reward D₁*guardPrice recipe u.n≤
      cap+v*flushUnit recipe u.n+reward D₂*guardPrice recipe u.n):
    FinishAt recipe C I prog sc u pc K y D₁ D₂ s n v limit cap:=by
  have tick:=jumpAt (C:=C) (I:=I) (σ:=lower b C (pack control Z p)) (H:=B) sm loc
  exact ⟨_,_,l,z,v₁,run.append (.one tick),live,labels,addr,fee⟩

#print axioms Dock.seated
#print axioms jumpPaid
end WordAudit.Clock.Agenda.Send
