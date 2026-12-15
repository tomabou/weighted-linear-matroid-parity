import WordGrowQuietGate
import WordAuditRate
import WordLapseSeal
import WordTurnRoles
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

/-- Small allowance used by the rank-one and ordinary roster restoration path. -/
def allowance (a:Recipe .rect (2*k) (4*k+1)) (n A:Nat):Nat:=
  6*unitCap a n+A*(n*width n*logUnit n)

def Frames (D N:Nat) (X Z:RollCode.Tape F):Prop:=
  ∀ i, (D+42*N ≤ i ∧ i < D+48*N ∨ D+63*N ≤ i ∧ i < D+64*N) → Z.ix i = X.ix i

theorem Frames.trans {O:RollCode.Tape F} (x:Frames D N X Z) (y:Frames D N Z O):
    Frames D N X O:=fun i hi=>(y i hi).trans (x i hi)

theorem Frames.retained
    (h:Frames (directory tab u.n) nn X Z)
    (v:Seal.kept (directory tab u.n) nn u X) (legal:u.Legal)
    (at₀:Shelf.Atlas (lower b C (pack control X p)) (directory tab u.n) nn (grand u)):
    Seal.kept (directory tab u.n) nn u Z ∧
    Shelf.Atlas (lower b C (pack control Z pc)) (directory tab u.n) nn (grand u):=by
  have hn:0<u.n:=Nat.le_trans legal.1 legal.2.1
  refine ⟨⟨(h _ ?_).trans v.1,(h _ ?_).trans v.2⟩,at₀.keep ?_⟩
  · unfold Seal.slot physical;omega
  · unfold Seal.slot physical;omega
  intro i lo hi
  have e:=Shelf.layout (D₀:=directory tab u.n) at₀.okay at₀.small
  unfold Shelf.rbuf Shelf.lbuf Shelf.mark at e
  have sz:Small b i:=at₀.room.down (by omega)
  unfold Shelf.cells at lo
  change (idx b (Z.ix (idx b i).val)).val=(idx b (X.ix (idx b i).val)).val
  rw [idx_eq sz,h _ (by omega)]

structure Post (a:Recipe .rect (2*k) (4*k+1)) (prog:List Code)
    (u:ParityCode.Input F P) (x y:Sheet F P) (bill:Bill) (control:Ctrl F P)
    (X Z:RollCode.Tape F) (Y J:File b) (name:Nat→Nat) (buf:FiveStore.Store F)
    (pc top n n' v j A:Nat):Prop where
  start:Start prog u (pack control Z pc) n'
  fits:n≤n'
  bound:n'≤n+allowance a u.n A+wordCap a u.n
  bufOk:Buffer a.tab buf (physical u.n) (FiveBound.width u.n) (directory a.tab u.n) Z
  model:WordField.Model y.line name (freshTop x bill top) buf
  dir:Pane.Directory b n' (directory a.tab u.n) (physical u.n) Z y.line name
  space:directory a.tab u.n+physical u.n*physical u.n≤Z.ix (header a.tab+1)
  keep:Frames (directory a.tab u.n) (physical u.n) X Z
  base:FieldCPU.Gift.Restore.Keeps Y J
  co:Const J.env
  cost:j+FiveStore.width buf*flushUnit a u.n≤v*flushUnit a u.n+allowance a u.n A

/-- Additional scalar terms needed while settling one release. -/
def fast (u:ParityCode.Input F P) (c:Nat):Nat:=
  let G:=grand u
  let d:=height G
  (50000*physical u.n + 14*(2^d) + (2^d)*d*(45+WordRAM.queryCost (highRows u) (highWidth u) 2)
    + 10000*G*d)*(c+1)

theorem fastBound (legal:u.Legal) (r:Invoice F P):
    fast u r.tick.children.length≤4000000*(u.n*width u.n*logUnit u.n)*eventSlots r:=by
  let L:=logUnit u.n
  let w:=width u.n
  let D:=u.n*w*L
  have hn:0<u.n:=Nat.le_trans legal.1 legal.2.1
  have hw:0<w:=FiveBound.width_pos hn
  have hl:0<L:=by unfold L logUnit;omega
  have b:=WordPhaseLog.grand_ge legal
  have t:=slotsGrowth legal
  have q:45+WordRAM.queryCost (highRows u) (highWidth u) 2≤400*w:=by
    rw [WordAudit.two_query_cost];unfold w at *;omega
  have hd:height (grand u)≤9*L:=by
    have:=(growth legal).2.1
    unfold height L;omega
  have span:2^(height (grand u))≤24*u.n:=by
    have e:(Shelf.span (grand u))≤12*grand u:=(Shelf.small _ (Shelf.deck legal).1).2.1
    unfold Shelf.span at e;omega
  have n₁:u.n≤D:=(Nat.le_mul_of_pos_right _ hw).trans (Nat.le_mul_of_pos_right _ hl)
  have pa:=Nat.mul_le_mul (Nat.mul_le_mul span hd) q
  rw [show 24*u.n*(9*L)*(400*w)=86400*D by unfold D;ring] at pa
  have pb:=Nat.mul_le_mul (Nat.mul_le_mul_left 10000 b) hd
  have eq:10000*(2*u.n)*(9*L)≤180000*D:=by
    rw [show 10000*(2*u.n)*(9*L)=180000*(u.n*L) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hw))
  have ev:r.tick.children.length+1≤eventSlots r:=by unfold eventSlots;omega
  unfold fast physical
  exact Nat.mul_le_mul (by change _≤4000000*D;omega) ev


def rate (a:Recipe .rect (2*k) (4*k+1)) (A:Nat):Nat:=surcharge a (2000000+(4000000+A))

def prefixCost (a:Recipe .rect (2*k) (4*k+1)) (u:ParityCode.Input F P)
    (x y:Sheet F P) (i:Nat) (r:Invoice F P):Nat:=
  2*(trade u+1)+fast u r.tick.children.length+release a u x y i r+200000*(physical u.n+1)

theorem enough (a:Recipe .rect (2*k) (4*k+1)) (A:Nat)
    (legal:u.Legal) (tr:Debit ok D₁ y D₂ bill) (track:Tracked u x D₁)
    (real:Pairs.Realized sc u x i inv.tick):
    prefixCost a u x y i inv + allowance a u.n A+303+refreshFee u (x,y) ≤
      quietFee a u x y (rate a A) inv:=by
  have pad:=releaseWithRoles a legal (4000000+A) tr track real
  have ev:1≤eventSlots inv:=by unfold eventSlots;omega
  have sc₀:=fastBound legal inv
  have tax:=Nat.le_mul_of_pos_right (A*(u.n*width u.n*logUnit u.n)) ev
  have trm:6*unitCap a u.n≤(4000000+A+1)*unitCap a u.n*eventSlots inv:=
    Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.le_mul_of_pos_right _ ev)
  rw [Nat.add_mul ((4000000+A)*_) _ (eventSlots inv)] at pad
  rw [Nat.add_mul 4000000 A, Nat.add_mul (4000000*_)] at pad
  unfold prefixCost allowance quietFee rate netFee
  unfold turnBase at pad
  omega


theorem Post.finish
    (d:Enrolled a.tab u sc x y V M m K top H)
    (en:Enabled a.tab sc u x) (input:WordSize.Axis.Integers sc u W) (bound:3*WordSize.maxPrice u W≤K)
    (tr:Debit ok D₁ y D₂ bill) (step:ok.step=some y) (loss:Stamp.Snapshot.loss x bill=some i)
    (pair:Linear.RoomFor b 2 1 K (highWidth u) 1 1)
    (room:Bias.Account.Rise.Room b (highWidth u) K (highRows u) (2000*grand u+10)
      (Bias.Account.Rise.priceAt u))
    (free:m+1+addRows x y≤2000*grand u+10)
    (alloc:WordOrbit.Address.Room u D₁ top)
    (track:Tracked u x D₁) (real:Pairs.Realized sc u x i inv.tick)
    (blank:control.result=[]) (fits:prog.length≤n) (dest:pc≤n)
    (archive:Seal.kept (directory a.tab u.n) nn u X)
    (atlas:Shelf.Atlas (lower b C (pack control X g)) (directory a.tab u.n) nn (grand u))
    (res:n≤z+reserveAt a u+prefixCost a u x y i inv)
    (p₀:Run C I prog s (.step t) j₁) (cost:j₁≤prefixCost a u x y i inv)
    (p₁:Run C I prog t (.step (FieldCPU.state C B (pack control Z p))) j)
    (resumed:Post a prog u x y bill control X Z H B name buf p top n n₁ v j A₀)
    (loc:At p (autoAt p pc) prog) (pos:Small b (p+195)):
    FinishAt a C I prog sc u pc K y D₁ D₂ s z v (m+1+addRows x y)
      (quietFee a u x y (rate a A₀) inv)
      (directory a.tab u.n+nn*nn) (reserveAt a u):=by
  have le:=enough a A₀ en.legal tr track real
  obtain ⟨sv,sa⟩:=resumed.keep.retained (pc:=p) archive en.legal atlas
  have data:=d.move resumed.base resumed.co
  obtain ⟨G,l,j₂,run,c,live,cap⟩:=readyAt (C:=C) (I:=I) data en input bound tr step loss pair room
    free alloc resumed.start blank (fits.trans resumed.fits) (dest.trans resumed.fits) resumed.bufOk
    resumed.model resumed.dir sv sa resumed.space (Nat.le_refl _) loc pos
  have control:reward D₁*guardPrice a u.n≤reward D₂*guardPrice a u.n:=
    Nat.mul_le_mul_right _ (by have:=WordOrbit.Address.charge tr;omega)
  have h:=resumed.bound
  have q:=resumed.cost
  exact ⟨_,_,l,n₁,_,p₀.append (p₁.append run),live,cap,by omega,by omega⟩

#print axioms Post.finish


end Lapse
end High
end WordAudit.Clock.Agenda.Send
