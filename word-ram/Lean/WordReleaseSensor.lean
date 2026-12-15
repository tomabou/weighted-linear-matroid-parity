import WordAuditPairSense
import WordFieldChartNative
import WordFieldReturnRedirect
import WordFieldReturnEqual
import WordSpotNegative
import WordBiasWired
import WordHighSelector
import WordFieldReturnRelay
import WordHighQuotes
import WordAuditBindInitial
import WordFieldReturnHot
namespace WordAudit.Schur
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding one
open PortScanArena (lift liftRun)
open StencilShearScalar (Preserve Saved)
open StencilRelink (Buffer)
open TensorBlocks (Table)
open FiveStore (Store)
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {x y z : Ctrl F P} {sc:Scalars P} {u:Input F P}
  {s:Store F} {t:Table} {N w D i j d r k a c:Nat}

def rawSense (t:Table):PortChart.Cmd:=
  lift (pair t 24 23) ;;ₚ
  fork (.zero (.reg 1))
    (lift (pair t 22 24) ;;ₚ
      fork (.zero (.reg 1)) (block [.lit 21 0]) (block [.lit 21 1]))
    (block [.lit 21 1])

def rawPrice (t:Table) (w:Nat):Nat:=2*(2+StencilRawRead.cost t w)+5

theorem rawBoth (sc:Scalars P) (u:Input F P)
    (b:Buffer t s N w D (tape x)) (room:N≤64*w*w)
    (ld:x.index 22=d) (lr:x.index 23=r) (hd:d<N) (hr:r<N)
    (li:x.index 24=i) (hi:i<N):
    ∃ y,Runs sc u (rawSense t) x y (rawPrice t w) ∧ Preserve (tape x) (tape y) ∧
      (y.index 21=if FiveStore.eval s i r≠0 ∨ FiveStore.eval s d i≠0 then 1 else 0):=by
  obtain ⟨A,q,f,v,_⟩:=readPair b room (by decide:22≤24) (by decide:22≤23)
    li lr hi hr
  let L:=RollCode.pack x A x.pc
  have e:Runs sc u (lift (pair t 24 23)) x L (2+StencilRawRead.cost t w):=liftRun sc u q
  by_cases left:FiveStore.eval s i r=0
  · have u₁:L.field 1=0:=v.trans left
    obtain ⟨B,q',g,v',_⟩:=readPair (f.live b) room (by decide:22≤22) (by decide:22≤24)
      ((f.fixed 22 (by unfold Saved;decide)).trans ld)
      ((f.fixed 24 (by unfold Saved;decide)).trans li) hd hi
    let R:=RollCode.pack L B L.pc
    have e':Runs sc u (lift (pair t 22 24)) L R (2+StencilRawRead.cost t w):=liftRun sc u q'
    by_cases right:FiveStore.eval s d i=0
    · have u₂:R.field 1=0:=v'.trans right
      have a:Runs sc u (block [.lit 21 0]) R (mark R 0) 1:=straight sc u R _
      refine ⟨mark R 0,(e.seq (Runs.yes (d:=.zero (.reg 1)) u₁
        (e'.seq (Runs.yes (d:=.zero (.reg 1)) u₂ a _)) _)).mono (by unfold rawPrice;omega),
        (f.trans g).trans (kept R 0),?_⟩
      rw [ite_eq_right (by simp [left,right])];rfl
    have u₂:R.field 1≠0:=fun h=>right (v'.symm.trans h)
    have a:Runs sc u (block [.lit 21 1]) R (mark R 1) 1:=straight sc u R _
    refine ⟨mark R 1,(e.seq (Runs.yes (d:=.zero (.reg 1)) u₁
      (e'.seq (Runs.no (d:=.zero (.reg 1)) u₂ a _)) _)).mono (by unfold rawPrice;omega),
      (f.trans g).trans (kept R 1),?_⟩
    rw [ite_eq_left (Or.inr right: FiveStore.eval s i r≠0 ∨ FiveStore.eval s d i≠0)];rfl
  have u₁:L.field 1≠0:=fun h=>left (v.symm.trans h)
  have a:Runs sc u (block [.lit 21 1]) L (mark L 1) 1:=straight sc u L _
  refine ⟨mark L 1,(e.seq (Runs.no (d:=.zero (.reg 1)) u₁ a _)).mono (by unfold rawPrice;omega),
    f.trans (kept L 1),?_⟩
  rw [ite_eq_left (Or.inl left: FiveStore.eval s i r≠0 ∨ FiveStore.eval s d i≠0)];rfl


open WordRAM WordRAM.Ordinary WordRAM.Native WordRAM.FieldCPU
open ChartNative (Clean code)

theorem clean_rawSense (t:Table):Clean (rawSense t):=by
  have z (n:Nat):Clean (block [.lit 21 n]):=by
    intro pc
    simp only [PortChart.block]
    repeat first | apply clean.cat | apply clean.one rfl | exact fun _ h=>False.elim (List.not_mem_nil h)
  exact Clean.seq (Clean.lift _) (Clean.fork (fun _=>rfl)
    (Clean.seq (Clean.lift _) (Clean.fork (fun _=>rfl) (z 0) (z 1))) (z 1))


def hitSense (t:Table):PortChart.Cmd:=block [.lit 20 0] ;;ₚ
  fork (.le 21 20) (block [.lit 21 0]) (rawSense t)

def hitPrice (t:Table) (w:Nat):Nat:=rawPrice t w+4

theorem clean_hitSense (t:Table):Clean (hitSense t):=by
  have z (n:Nat):Clean (block [.lit n 0]):=by
    intro pc
    simp only [PortChart.block]
    repeat first | apply clean.cat | apply clean.one rfl | exact fun _ h=>False.elim (List.not_mem_nil h)
  exact Clean.seq (z 20) (Clean.fork (fun _=>rfl) (z 21) (clean_rawSense _))

theorem hitBoth (sc:Scalars P) (u:Input F P)
    (b:Buffer t s N w D (tape x)) (room:N≤64*w*w)
    (ld:x.index 22=d) (lr:x.index 23=r) (hd:d<N) (hr:r<N)
    (li:x.index 24=i) (hi:i<N):
    ∃ y,Runs sc u (hitSense t) x y (hitPrice t w) ∧ Preserve (tape x) (tape y) ∧
      (y.index 21=if x.index 21≠0 ∧ (FiveStore.eval s i r≠0 ∨ FiveStore.eval s d i≠0)
        then 1 else 0):=by
  let L:=setI x 20 0
  have keep:Preserve (tape x) (tape L):=by
    refine ⟨?_,fun _ _ _=>rfl⟩
    intro i hi
    unfold Saved at hi
    exact set_ne x 0 (show i≠20 by omega)
  have boot:Runs sc u (block [.lit 20 0]) x L 1:=straight sc u x _
  have t0:L.index 20=0:=rfl
  have t1:L.index 21=x.index 21:=rfl
  by_cases empty:x.index 21=0
  · have v:L.index 21≤L.index 20:=by omega
    have a:Runs sc u (block [.lit 21 0]) L (mark L 0) 1:=straight sc u L _
    refine ⟨_,(boot.seq (Runs.yes (d:=.le 21 20) v a _)).mono (by unfold hitPrice;omega),
      keep.trans (kept L 0),?_⟩
    rw [ite_eq_right (fun h=>h.1 empty)];rfl
  have v:¬L.index 21≤L.index 20:=by omega
  obtain ⟨B,q',g,v'⟩:=rawBoth sc u (keep.live b) room
    ((keep.fixed 22 (by unfold Saved;decide)).trans ld)
    ((keep.fixed 23 (by unfold Saved;decide)).trans lr) hd hr
    ((keep.fixed 24 (by unfold Saved;decide)).trans li) hi
  refine ⟨B,(boot.seq (Runs.no (d:=.le 21 20) v q' _)).mono (by unfold hitPrice;omega),
    keep.trans g,?_⟩
  simpa only [and_iff_right (show x.index 21≠0 from empty)] using v'

variable {b f n ret:Nat}
theorem rawNative (sc:Scalars P) (C:Codec F f) (H:File b) (weights:Ix b→Word b)
    (front back:List Native.Code)
    (buf:Buffer t s N w D (tape x)) (room:N≤64*w*w)
    (ld:x.index 22=d) (lr:x.index 23=r) (hd:d<N) (hr:r<N)
    (li:x.index 24=i) (hi:i<N)
    (pre:Start (code (hitSense t) front ret back) u (jump x front.length) n)
    (retOk:ret≤n) (space:Small b (n+hitPrice t w)):
    ∃ (y:Ctrl F P) (l:Nat),
      Native.Run C ⟨image b C u,weights⟩ (code (hitSense t) front ret back)
        (state C H (jump x front.length)) (.step (state C H (jump y ret))) l ∧
      l≤hitPrice t w+1 ∧ Preserve (tape x) (tape y) ∧ Buffer t s N w D (tape y) ∧
      (y.index 21=if x.index 21≠0 ∧ (FiveStore.eval s i r≠0 ∨ FiveStore.eval s d i≠0) then 1 else 0) ∧
      Start (code (hitSense t) front ret back) u (jump y ret) (n+hitPrice t w):=by
  obtain ⟨y,q,fixed,key⟩:=hitBoth sc u buf room ld lr hd hr li hi
  obtain ⟨l,fee,done,path⟩:=ChartNative.run C H weights front back ret (hitSense t) (clean_hitSense t)
    q pre space
  have grow (m:Nat) (h:m≤n+l):m≤n+hitPrice t w:=Nat.le_trans h (Nat.add_le_add_left fee _)
  refine ⟨y,l+1,path,Nat.add_le_add_right fee 1,fixed,fixed.live buf,key,?_⟩
  exact ⟨⟨by change ret≤_;omega,fun k=>grow _ (done.moves.2 k)⟩,
    grow _ done.prog,grow _ done.rows,grow _ done.pairs,grow _ done.columns⟩


#print axioms rawNative
end WordAudit.Schur

namespace WordAudit.Schur
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open RebuildRetire (retired shorter)
open ForestLine (Touch)
open ParityBud (schur)
open FiveStore (Store eval)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {X:Frontline F P} {w:Books P}
  {k top N:Nat} {S:Store F} {name:Nat→Nat} {δ:ParityPrice.Lex P}

local notation "d₀" => (Prod.fst (w.link k))
local notation "r₀" => (Prod.snd (w.link k))
local notation "p₀" => parent X w k
local notation "g₀" => gate X w k


open WordRAM WordRAM.Ordinary WordRAM.Native WordRAM.FieldCPU
open ChartNative (Clean code)
open ParityMachine ParityRectRun PortChart
open StencilShearScalar (Preserve)
open StencilRelink (Buffer)
open TensorBlocks (Table)
variable {x:Sheet F P} {t:Table} {b f n ret W D:Nat}


open WordRAM.Native.Low32
open WordRAM.FieldCPU.DonorScan.Deck (Site)
open WordBootGate (save)
open RollCode (pack Tape)
variable {U:Tape F} {ctrl:Ctrl F P} {H:File b}


open Chrono.Tint (Reads load)
open Chrono.Tint.Entry (Primed)
open Flat.Freeze (passage setReg)
open Probe (Lines index)
variable {v j pc:Nat} {ρ:Env b} {h:Mem b} {σ:State b f}
  {I:InputROM b f} {C:Codec F f} {prog:List Native.Code}


open Chrono.Tint.Entry (applyPair Wired)
open BoardCalendar BoardWalk
variable {l:Log F P} {q:Tiles} {pool cells:Nat→Roster} {e p t' d':Nat}
  {xs:Legs} {G:ParityBR.Graph Nat} {out:Book P} 



open WordAudit.Pairs
open WordAudit.Pairs.Build (Half Aim Frame)

open PortChart.Exit.Doorway.Resident (quotation)


open FieldCPU.Arena (Shown pinned)
open WordBootAuxCPU (atPC)
open WordAudit.Pairs.Reply (mixed Entered)
open Chrono.Tint (number)
open Chrono (tracks)
variable {A:Mem b} {tx:WordAudit.Tick F P} {idx:Nat} {front back:List Native.Code}
    {weights:Ix b→Word b}

local notation "Tab" => StencilPort.header t
local notation "Q" => qtile u x k
local notation "X₀" => x.pre.line
local notation "nn" => PortBill.physical u.n
local notation "cut" => List.length (prelude front t)
local notation "amt" => quotation t nn W (List.length (Tiles.units Q))
local notation "image₀" => receiver front back t


local notation "P₀" => parent X₀ x.book k
local notation "G₀" => gate X₀ x.book k
local notation "J₀" => Tiles.mate Q (Tiles.t Q)
local notation "exitPC" => endAt front t

variable {ticket:Pocket F P}


open WordOrbit.Stamp (Patch Birth)
open RebuildMove (bud)
open WordClockMin (hgt role o bid)
variable {B:RebuildLive.State F (ParityPrice.Lex P)} {g r:Nat} {mk:k∈B.w.keys}


def edges (S:Store F) (name:Nat→Nat) (X:Frontline F P) (w:Books P) (k:Nat) : Prop :=
  eval S (name (parent X w k)) (name (w.link k).2) ≠ 0 ∨
  eval S (name (w.link k).1) (name (parent X w k)) ≠ 0

theorem oldTouch (a:Station sc u X w) (mk:k∈w.cs) (pay:w.falling X.desk X.mark k=true)
    (cab:Cabinet X w) (m:WordField.Model X name top S)
    (cash:Station.Cascade (l.before (a.shiftBoard δ) δ) (a.shiftBoard δ)
      k g₀ p₀ mk sc δ q pool e p xs cells G t' d' out):
    Touch (a.shiftBoard δ).M p₀ (bud (a.shiftBoard δ).w k) ↔ edges S name X w k:=by
  obtain ⟨ld,lr⟩:=links a mk
  have sparse:=a.armed.ready.live.sparse
  have hp:=(Shelf.places sparse (survived a mk pay cab).1).1
  have hd:WordField.live X d₀:=List.mem_append_left _ ld
  have hr:WordField.live X r₀:=List.mem_append_right _ lr
  have bk:=cash.paid
  obtain ⟨_,_,notip⟩:=bk.neg.locates bk.old bk.chart mk
  change ¬Touch X.desk.shelf.M p₀ (w.tip k) at notip
  change Touch X.desk.shelf.M p₀ (w.stalk k) ↔ _
  unfold edges
  rw [←m.eq _ hp _ hr,←m.eq _ hd _ hp]
  have no1:¬X.desk.shelf.M p₀ d₀≠0:=fun e=>Shelf.noCross sparse ld (sparse.2 _ _ e).2
  have no2:¬X.desk.shelf.M r₀ p₀≠0:=fun e=>Shelf.noCross sparse (sparse.2 _ _ e).1 lr
  unfold Books.tip at notip
  unfold Books.stalk
  split
  next h=>
    rw [ite_eq_left h] at notip
    exact ⟨fun t=>.inl (t.resolve_right no2),fun t=>.inl (t.resolve_right (fun z=>notip (.inr z)))⟩
  next h=>
    rw [ite_eq_right h] at notip
    exact ⟨fun t=>.inr (t.resolve_left no1),fun t=>.inr (t.resolve_left (fun z=>notip (.inl z)))⟩

theorem oldTest (a:Station sc u X w) (mk:k∈w.cs) (pay:w.falling X.desk X.mark k=true)
    (cab:Cabinet X w) (m:WordField.Model X name top S)
    (same:l.desk=X.desk) (next:Station sc u (X.shift δ) (w.tick X.desk X.mark δ))
    (cash:Station.Cascade (l.before (a.shiftBoard δ) δ) (a.shiftBoard δ)
      k g₀ p₀ mk sc δ q pool e p xs cells G t' d' out)
    (orientation:pick v g₀ j=(e,p)):
    let Z:=((l.before (a.shiftBoard δ) δ).openArm (a.shiftBoard δ) k mk δ q pool p₀ p xs).shade cells
    let b:=X.desk.s
    Log.mustFold Z.desk p p₀=true ↔
      ((v≠0 ∧ edges S name X w k) ∧
       half sc (b.g.h p₀-b.origin)+half sc (b.g.h (w.stalk k)-b.origin)=δ-b.origin):=by
  intro Z b
  have forward:e=g₀ ↔ v≠0:=by
    unfold pick at orientation
    split at orientation
    next h=>
      obtain ⟨_,eq⟩:=Prod.mk.inj orientation
      exact iff_of_false (fun z=>cash.thread.arm.distinct (z.trans eq)) (fun ne=>ne h)
    next h=>exact iff_of_true (Prod.mk.inj orientation).1.symm h
  have t:=preOnly cash
  dsimp only at t
  rw [forward,oldTouch a mk pay cab m cash] at t
  rw [t]
  change (_ ∧ _) ↔ _
  rw [and_comm]
  have after:(l.tick δ).desk=(X.shift δ).desk:=congrArg (fun a:Desk F P=>a.bump δ) same
  have back:=Log.earlierEq (next.exposure after)
  have old:l.desk.LiveState sc:=same.symm ▸ a.armed.ready.live
  have pr:l.desk.s.g.role p₀=.plus:=(testCash cash).1
  have bd:l.desk.s.g.role (w.stalk k)=.plus:=(testCash cash).2.1
  change _ ∧ (half sc (l.earlier next.board δ p₀-l.desk.s.origin)+
    half sc (l.earlier next.board δ (w.stalk k)-l.desk.s.origin)=δ-l.desk.s.origin) ↔ _
  rw [back.sender old.book pr,back.sender old.book bd,same]

#print axioms oldTouch
#print axioms oldTest
end WordAudit.Schur
namespace WordAudit.Schur
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open RebuildRetire (retired shorter)
open ForestLine (Touch)
open ParityBud (schur)
open FiveStore (Store eval)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {X:Frontline F P} {w:Books P}
  {k top N:Nat} {S:Store F} {name:Nat→Nat} {δ:ParityPrice.Lex P}

local notation "d₀" => (Prod.fst (w.link k))
local notation "r₀" => (Prod.snd (w.link k))
local notation "p₀" => parent X w k
local notation "g₀" => gate X w k


open WordRAM WordRAM.Ordinary WordRAM.Native WordRAM.FieldCPU
open ChartNative (Clean code)
open ParityMachine ParityRectRun PortChart
open StencilShearScalar (Preserve)
open StencilRelink (Buffer)
open TensorBlocks (Table)
variable {x y:Ctrl F P} {t:Table} {b f n ret W D:Nat}


open WordRAM.Native.Low32
open WordRAM.FieldCPU.DonorScan.Deck (Site)
open WordBootGate (save)
open RollCode (pack Tape)
variable {U:Tape F} {ctrl:Ctrl F P} {H:File b}

structure Inputs (Y:Tape F) (X:Frontline F P) (w:Books P) (k:Nat) (name:Nat→Nat):Prop where
  ld:Y.ix 22=name (w.link k).1
  lr:Y.ix 23=name (w.link k).2
  li:Y.ix 24=name (parent X w k)

theorem retained (C:Codec F f) (weights:Ix b→Word b)
    (front back:List Native.Code) (c:Const H.env)
    (a:Station sc u X w) (mk:k∈w.cs) (pay:w.falling X.desk X.mark k=true)
    (cab:Cabinet X w) (m:WordField.Model X name top S) (high:top≤N) (δ:ParityPrice.Lex P)
    (buf:Buffer t S N W D U) (cap:N≤64*W*W) (vis:Present H.main N X w k name)
    (ceiling:25<U.ix (StencilPort.header t+1)) (nn:N≤n)
    (pre:Start (chart t front ret back) u (pack ctrl U front.length) n)
    (retOk:ret≤n) (st:front.length+24≤n) (space:Small b (n+price t W)):
    ∃ (y:Ctrl F P) (l:Nat),
      Native.Run C ⟨image b C u,weights⟩ (chart t front ret back)
        (state C H (pack ctrl U front.length)) (.step (state C (save H .hit 0) (jump y ret))) l ∧
      l≤price t W+52*N+2001 ∧ Kept U (tape y) ∧ Buffer t S N W D (tape y) ∧
      Inputs (tape y) X w k name ∧
      (∀i,pick (y.index 21) g₀ i=BoardCalendar.orient (a.shiftBoard δ) k p₀ g₀ i mk) ∧
      Start (chart t front ret back) u (jump y ret) (n+price t W):=by
  let G:=save H .hit 0
  have ready:Const G.env:=⟨c.one,c.neg,c.space⟩
  have sm:Small b (front.length+24):=space.down (by omega)
  obtain ⟨j,q,fee⟩:=issue (C:=C) (I:=⟨image b C u,weights⟩) (X:=U) (ctrl:=ctrl)
    (layout t front ret back sm) c (vis.loaded c a mk pay cab) (vis.loaded ready a mk pay cab)
  obtain ⟨z,_,_⟩:=physical a mk pay cab m high δ
  have hd:=z.row;have hr:=z.col;have hp:=z.incoming;have hg:=z.entry
  let V:=header U (name d₀) (name r₀) (name p₀) (name g₀)
  have first:Start (chart t front ret back) u (pack ctrl V (front.length+24)) n:=
    progress pre st (by exact ⟨by omega,by omega,by omega,by omega⟩)
  have pc:(front++send front.length).length=front.length+24:=by rw [List.length_append];rfl
  rw [←pc] at first
  obtain ⟨y,l,path,cost,tie,fresh,_,answer,result⟩:=release (x:=pack ctrl V 0) C G weights
    (front++send front.length) back a mk pay cab m high δ (room buf ceiling _ _ _ _) cap
    rfl rfl rfl rfl first retOk space
  rw [pc] at path
  refine ⟨y,_,q.append path,by omega,⟨?_,?_⟩,fresh,⟨?_,?_,?_⟩,answer,result⟩
  · intro i h
    exact (tie.fixed i (by unfold StencilShearScalar.Saved;omega)).trans (stable _ _ _ _ (by omega))
  · intro i hi lt
    apply tie.mem _ hi
    change i<V.ix 2
    rw [show V.ix 2=U.ix 2 from stable _ _ _ _ (by decide)]
    exact lt
  · exact tie.fixed 22 (by unfold StencilShearScalar.Saved;decide)
  · exact tie.fixed 23 (by unfold StencilShearScalar.Saved;decide)
  exact tie.fixed 24 (by unfold StencilShearScalar.Saved;decide)

#print axioms retained
end WordAudit.Schur
namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
  WordForest25 ForestLine.Executable WordRelative WordRelative.Signed
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source WordRadixTrace WordTags 
open PortController (grand)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {a : Sheet F P}
  {b f m r w W : Nat} {H : File b} {σ : State b f}
  {C : Codec F f} {I : InputROM b f} {code : List Code}
  {V : Store} {M : Nat → Int} {dec : Coord→Option Nat}
  {h : Enabled T sc u a} {x : a.line.desk.s.Sender}
  {o y : Nat→Int} {i j k : Nat}


variable {K : Nat} {ls : List Nat} {X Y Z : ParityPrice.Lex P} {α β γ : Nat→Int}


namespace Alarm
open WordClockMin (hgt role both)
open Stitch (Resident)
open Reopen PortChart.Exit.RoundState
variable {L R : ParityPrice.Lex P} {post : Sheet F P}
  {D E : PortLedger.Record} {bill : Bill}

theorem Quote.hitOrigin (q : Quote sc u post X L R)
    (p : TripleTable H V M m r w K)
    (one:atReg H.env .labels 1)
    (left middle right : Adr) (target : Nat)
    (fst : fetch code σ = .prepare (triple left middle right))
    (snd : fetch code (next σ) = .branch (nzBit digitRow) (nzBit compareGram) target)
    (ord : (WordRAM.order r w).filterMap dec=(Ground u).reverse)
    (ok : ∀ c n,dec c=some n → n∈Ground u)
    (ai : Resident sc (Ground u) V M dec m (labelAt σ left) L)
    (aj : Resident sc (Ground u) V M dec m (labelAt σ middle) R)
    (focus : Bias.Focused sc u post V M dec m (labelAt σ right))
    (max : Small b (3*K))
    (room : Room b 3 1 16 w) :
    ∃ q, Run C I code ⟨σ,H⟩
      (.step ⟨if X= -WordClockMin.o post then go (next σ) target else next (next σ),
        setup σ H (triple left middle right)⟩) q ∧
      q ≤ 93+233*r+60*w ∧ TripleTable (setup σ H (triple left middle right)) V M m r w K := by
  obtain ⟨_,_,li,lj,s⟩ := q.read ai aj ok
  obtain ⟨β,piece,lk,sm⟩:=focus.value
  have rule:X= -WordClockMin.o post ↔ X+WordClockMin.o post=0:=by grind only
  simp only [rule]
  refine p.equal (sc:=sc) one left middle right target fst snd ord li lj lk (s.amount.add piece)
    ?_ ?_ max room
  · intro i _
    have:=s.centered i
    have:=sm i
    dsimp only
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro i (rfl|rfl|rfl)
  · exact ai.live
  · exact aj.live
  · exact focus.live

theorem hitQuote (a0 : Rotor.Ready sc u a) (rest : Rest sc u a.line a.book)
    (ip : role a i=.plus) (jp : role a j=.plus)
    (live:j∈a.line.desk.shelf.axes)
    (basis:post.line.desk.shelf.B=a.line.desk.shelf.B) :
    let l:=half sc (hgt a i-WordClockMin.o a)
    let r:=half sc (hgt a j-WordClockMin.o a)
    Quote sc u post (l+r) l r:=by
  intro l r
  have q:=(quotePair (g:=(i,j)) a0 rest ip live (.inl jp)).basis basis
  have yes:both a (i,j)=true:=decide_eq_true ⟨ip,jp⟩
  rw [←q.1] at q
  simpa only [l,r,legs,yes,ite_true] using q

#print axioms Quote.hitOrigin
#print axioms hitQuote
end Alarm
end WordRAM.Native

namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
  WordForest25 ForestLine.Executable WordRelative WordRelative.Signed
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source WordRadixTrace WordTags 
open PortController (grand)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {a : Sheet F P}
  {b f m r w W : Nat} {H : File b} {σ : State b f}
  {C : Codec F f} {I : InputROM b f} {code : List Code}
  {V : Store} {M : Nat → Int} {dec : Coord→Option Nat}
  {h : Enabled T sc u a} {x : a.line.desk.s.Sender}
  {o y : Nat→Int} {i j k : Nat}


variable {K : Nat} {ls : List Nat} {X Y Z : ParityPrice.Lex P} {α β γ : Nat→Int}


namespace Alarm
open WordClockMin (hgt role both)
open Stitch (Resident)
open Reopen PortChart.Exit.RoundState
variable {L R : ParityPrice.Lex P} {post : Sheet F P}
  {D E : PortLedger.Record} {bill : Bill}

namespace TriggerBit
open WordBootAuxCPU (atPC)
open WordBootGate (save ownEnv captured captureAt)
open WordBootWeightInit (litAt)

def test : Expr:=.test (.reg .ti) (.reg .labels) (nzBit digitRow)

theorem check {h:Mem b} {ρ:Env b} {x:Int} {v:Nat} (one:atReg ρ .labels 1)
    (flag:atReg ρ .ti v) (dx:Eval h ρ digitRow x 55):
    ∃p n,Eval h ρ test p n ∧ n≤59 ∧
      ∀z:Int,(p<0 ∨ p=0 ∧ nzValue z≤0) ↔ v≠0 ∧ x=0 ∧ z=0:=by
  by_cases hv:v=0
  · subst v
    exact ⟨1,3,.yes (var_read flag) (var_read one),by decide,by intro z;simp⟩
  refine ⟨nzValue x,59,.no (var_read flag) (by omega) (nzRead one dx),by decide,?_⟩
  intro z
  exact (nzChoice x z).trans (and_iff_right hv).symm

def jump (pc:Nat):Code:=.branch test (nzBit compareGram) pc

variable {v pc hot :Nat}
theorem decideAt (quote : Quote sc u post X L R)
    (table:TripleTable H V M m r w K)
    (c:Low32.Const H.env) (flag:atReg H.env .ti v)
    (d:atReg H.env .dig 0) (bl:atReg H.env .blk 0) (count:atReg H.env .terms 3)
    (fst:code.getD pc (.ordinary .abort)=jump hot) (here:Small b pc)
    (ord:(WordRAM.order r w).filterMap dec=(Ground u).reverse)
    (ok:∀ c n,dec c=some n → n∈Ground u)
    (ai:Resident sc (Ground u) V M dec m i L)
    (aj:Resident sc (Ground u) V M dec m j R)
    (focus:Bias.Focused sc u post V M dec m k)
    (main:Packed H.main m 1 (triple i j k)) (aux:Packed H.aux m 1 (triple i j k))
    (max:Small b (3*K)) (room:Room b 3 1 16 w):
    ∃q,Tick C I code (atPC σ H pc)
      (.step (atPC σ H (if v≠0 ∧ X= -WordClockMin.o post then hot else pc+1))) q ∧
      q ≤ 73+233*r+60*w := by
  obtain ⟨α,β,li,lj,s⟩ := quote.read ai aj ok
  obtain ⟨γ,piece,lk,sm⟩:=focus.value
  have rule:X= -WordClockMin.o post ↔ X+WordClockMin.o post=0:=by grind only
  let ys:=triple i j k
  have call:Call H.env ys.length r w:=⟨count,table.br,table.bw⟩
  have primary: Eval H.main H.env digitRow (M i+M j+M k) 55:=by
    have cap:Small b (ys.length*(1*K)):=by simpa [ys,triple] using max
    have result:=digit_eval (xs:=ys) (r:=0) (d:=0) call.terms bl d main table.size cap table.main
    rw [show (WordGram.row M ys).1=M i+M j+M k by simp only [WordGram.row,ys,triple];omega] at result
    exact result
  obtain ⟨z,q,secondary,_,sgn,fee⟩ := WordRAM.compare_ok (xs:=ys) call aux table.aux table.norm room
  have matchRows (c : Coord) :
      combination V ys c=fill dec (fun i=>α i+β i+γ i) c := by
    cases eq : dec c <;> simp [ys,triple,combination,li,lj,lk,fill,eq]
    omega
  rw [project_scan dec _ (fun i=>α i+β i+γ i) _ matchRows,ord] at sgn
  have small:small32 (fun i=>α i+β i+γ i) (Ground u).reverse:=by
    intro i _
    have:=s.centered i
    have:=sm i
    dsimp only
    omega
  have choose:=(s.amount.add piece).coincident small sgn
  obtain ⟨p,n,ex,lim,yes⟩:=check c.one flag primary
  have path:=Do.branch (C:=C) (I:=I) (σ:=go σ pc) (H:=H) (target:=hot) ex (nzRead c.one secondary)
  have fin:chosen (go σ pc) H p (nzValue z) hot =
      .step (atPC σ H (if v≠0 ∧ X= -WordClockMin.o post then hot else pc+1)):=by
    unfold chosen atPC Ordinary.next go
    rw [idx_eq here];simp only [yes,choose,rule];split <;>rfl
  rw [fin] at path
  refine ⟨n+(q+2)+4,?_,?_⟩
  · unfold Tick Native.fetch atPC
    change Do C I (go σ pc) H (code.getD (idx b pc).val _) _ (n+(q+2)+4)
    rw [idx_eq here,fst];exact path
  change q ≤ 4+r*233+(4+w*60) at fee
  omega

def setUp (hot:Nat):List Code:=[
  .lit .terms 3,.lit .blk 0,.lit .dig 0,.capture .ti (.reg 21),jump hot]

def trim (H:File b) (σ:State b f):File b:=
  save (save (save (save H .terms 3) .blk 0) .dig 0) .ti (labelAt σ (.reg 21))

theorem setUpAt (front tail:List Code) (hot:Nat) (pc:Small b (front.length+4))
    (quote:Quote sc u post X L R)
    (table:TripleTable H V M m r w K) (c:Low32.Const H.env)
    (ord:(WordRAM.order r w).filterMap dec=(Ground u).reverse)
    (ok:∀ c n,dec c=some n → n∈Ground u)
    (ai:Resident sc (Ground u) V M dec m i L)
    (aj:Resident sc (Ground u) V M dec m j R)
    (focus:Bias.Focused sc u post V M dec m k)
    (main:Packed H.main m 1 (triple i j k)) (aux:Packed H.aux m 1 (triple i j k))
    (max:Small b (3*K)) (room:Room b 3 1 16 w):
    ∃q,Run C I (front++setUp hot++tail) (atPC σ H front.length)
      (.step (atPC σ (trim H σ)
        (if Probe.index σ 21≠0 ∧ X= -WordClockMin.o post then hot else front.length+5))) q ∧
      q≤79+233*r+60*w:=by
  let A:=save H .terms 3
  let B:=save A .blk 0
  let D:=save B .dig 0
  let Y:=trim H σ
  have fit:Fits b 3:=c.space.down (by decide)
  have entry (i:Nat) (hi:i<5):=WordBootCell.embedded front (setUp hot) tail i hi
  have bound (i:Nat) (hi:i<5):=pc.down (show front.length+i≤front.length+4 by omega)
  have e₀:=litAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.terms) (bound 0 (by decide))
    (entry 0 (by decide)) fit
  have e₁:=litAt (C:=C) (I:=I) (σ:=σ) (H:=A) (dst:=.blk) (bound 1 (by decide))
    (entry 1 (by decide)) fits_zero
  have e₂:=litAt (C:=C) (I:=I) (σ:=σ) (H:=B) (dst:=.dig) (bound 2 (by decide))
    (entry 2 (by decide)) fits_zero
  have e₃:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=D) (dst:=.ti) (a:=.reg 21) (bound 3 (by decide))
    (entry 3 (by decide))
  obtain ⟨q,e₄,fee⟩:=decideAt (C:=C) (I:=I) (σ:=σ) (H:=Y) (hot:=hot) (code:=front++setUp hot++tail)
    quote ⟨table.br,table.bw,table.aux,table.main,table.norm,table.size⟩
    ⟨c.one,c.neg,c.space⟩ (ownEnv D .ti (captured σ (.reg 21)))
    (ownEnv B .dig fits_zero) (ownEnv A .blk fits_zero) (ownEnv H .terms fit)
    (entry 4 (by decide)) pc ord ok ai aj focus main aux max room
  exact ⟨_,.more e₀ (.more e₁ (.more e₂ (.more e₃ (.one e₄)))),by omega⟩
#print axioms decideAt
#print axioms setUpAt
end TriggerBit
end Alarm
end WordRAM.Native
namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
  WordForest25 ForestLine.Executable WordRelative WordRelative.Signed
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source WordRadixTrace WordTags 
open PortController (grand)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {a : Sheet F P}
  {b f m r w W : Nat} {H : File b} {σ : State b f}
  {C : Codec F f} {I : InputROM b f} {code : List Code}
  {V : Store} {M : Nat → Int} {dec : Coord→Option Nat}
  {h : Enabled T sc u a} {x : a.line.desk.s.Sender}
  {o y : Nat→Int} {i j k : Nat}


variable {K : Nat} {ls : List Nat} {X Y Z : ParityPrice.Lex P} {α β γ : Nat→Int}


namespace Alarm
open WordClockMin (hgt role both)
open Stitch (Resident)
open Reopen PortChart.Exit.RoundState
variable {L R : ParityPrice.Lex P} {post : Sheet F P}
  {D E : PortLedger.Record} {bill : Bill}

namespace TriggerBit
open WordBootAuxCPU (atPC)
open WordBootGate (save ownEnv captured captureAt)
open WordBootWeightInit (litAt)

open Low32.Chrono.Relay.Wing (Began)
open Low32.Chrono.Tint (Reads load)
open WordBootWeightAbs (compAt)
open WordAudit.Pairs.Build (pickLive Gets)
open Virtual.Feed (peek readPrice)
variable {N p t v a₀ j₀:Nat} {book:Books P} {J:File b}

structure Holds (ρ:Env b) (N a p t k:Nat):Prop extends Low32.Const ρ where
  parent:atReg ρ .outer a
  mate:atReg ρ .hit p
  fresh:atReg ρ .inner t
  size:atReg ρ .seen N
  cut:atReg ρ .old k

def keep:List Code:=[
  .compute false .outer (.reg .blk),.compute false .inner (.reg .tj),
  .compute false .seen (.reg .terms)]

theorem keepAt (front tail:List Code) (pc:Small b (front.length+2))
    (st:Began H.env N a₀ p t r w) (cut:atReg H.env .old k):
    ∃Y,Run C I (front++keep++tail) (atPC σ H front.length)
      (.step (atPC σ Y (front.length+3))) 9 ∧ Y.main=H.main ∧ Y.aux=H.aux ∧
      atReg Y.env .blocks r ∧ atReg Y.env .width w ∧ Holds Y.env N a₀ p t k:=by
  have ent (i:Nat) (hi:i<3):=WordBootCell.embedded front keep tail i hi
  have fit (i:Nat) (hi:i<3):=pc.down (show front.length+i≤front.length+2 by omega)
  let A:=save H .outer a₀
  let B:=save A .inner t
  let Y:=save B .seen N
  have r₀:=compAt (C:=C) (I:=I) (σ:=σ) (H:=H) (r:=.outer) (fit 0 (by decide))
    (ent 0 (by decide)) (var_read st.left) st.left.fit
  have r₁:=compAt (C:=C) (I:=I) (σ:=σ) (H:=A) (r:=.inner) (fit 1 (by decide))
    (ent 1 (by decide)) (var_read (show atReg A.env .tj t from st.tip)) st.tip.fit
  have r₂:=compAt (C:=C) (I:=I) (σ:=σ) (H:=B) (r:=.seen) (fit 2 (by decide))
    (ent 2 (by decide)) (var_read (show atReg B.env .terms N from st.terms)) st.terms.fit
  exact ⟨Y,.more r₀ (.more r₁ (.one r₂)),rfl,rfl,st.blocks,st.width,
    ⟨⟨st.one,st.neg,st.space⟩,ownEnv H .outer st.left.fit,st.right,ownEnv A .inner st.tip.fit,
      ownEnv B .seen st.terms.fit,cut⟩⟩

def replay:List Code:=[
  .compute false .blk (.reg .outer),.compute false .dig (.reg .outer),
  .compute false .tj (.reg .inner),.compute false .terms (.reg .seen)]

theorem replayAt (front tail:List Code) (pc:Small b (front.length+3))
    (st:Holds H.env N a₀ p t k) (br:atReg H.env .blocks r) (bw:atReg H.env .width w):
    ∃Y,Run C I (front++replay++tail) (atPC σ H front.length)
      (.step (atPC σ Y (front.length+4))) 12 ∧ Y.main=H.main ∧ Y.aux=H.aux ∧
      Began Y.env N a₀ p t r w ∧ atReg Y.env .old k:=by
  have ent (i:Nat) (hi:i<4):=WordBootCell.embedded front replay tail i hi
  have fit (i:Nat) (hi:i<4):=pc.down (show front.length+i≤front.length+3 by omega)
  let A:=save H .blk a₀
  let B:=save A .dig a₀
  let D:=save B .tj t
  let Y:=save D .terms N
  have r₀:=compAt (C:=C) (I:=I) (σ:=σ) (H:=H) (r:=.blk) (fit 0 (by decide))
    (ent 0 (by decide)) (var_read st.parent) st.parent.fit
  have r₁:=compAt (C:=C) (I:=I) (σ:=σ) (H:=A) (r:=.dig) (fit 1 (by decide))
    (ent 1 (by decide)) (var_read (show atReg A.env .outer a₀ from st.parent)) st.parent.fit
  have r₂:=compAt (C:=C) (I:=I) (σ:=σ) (H:=B) (r:=.tj) (fit 2 (by decide))
    (ent 2 (by decide)) (var_read (show atReg B.env .inner t from st.fresh)) st.fresh.fit
  have r₃:=compAt (C:=C) (I:=I) (σ:=σ) (H:=D) (r:=.terms) (fit 3 (by decide))
    (ent 3 (by decide)) (var_read (show atReg D.env .seen N from st.size)) st.size.fit
  exact ⟨Y,.more r₀ (.more r₁ (.more r₂ (.one r₃))),rfl,rfl,
    ⟨⟨st.one,st.neg,st.space⟩,bw,ownEnv H .blk st.parent.fit,st.mate,ownEnv A .dig st.parent.fit,
      ownEnv B .tj st.fresh.fit,br,ownEnv D .terms st.size.fit⟩,st.cut⟩

theorem Holds.stable (st:Holds H.env N a₀ p t k) (same:Dynamic.Same H J):
    Holds J.env N a₀ p t k:=
  ⟨same.const st.toConst,(same.env _ (by decide) (by decide)).trans st.parent,
    (same.env _ (by decide) (by decide)).trans st.mate,
    (same.env _ (by decide) (by decide)).trans st.fresh,
    (same.env _ (by decide) (by decide)).trans st.size,
    (same.env _ (by decide) (by decide)).trans st.cut⟩

def halfLabel (e:Expr):Expr:=peek 2 (.add e (.reg .labels))
def keys : List (Expr × Expr):=[
  (halfLabel (.reg .outer),.reg .labels),
  (halfLabel (pickLive (.reg .old) true),.reg .labels),
  (peek 1 .zero,.reg .labels)]

structure Operands (h:Mem b) (w:Books P) (N k a i j l:Nat):Prop where
  tabs:WordAudit.Nest.Tabs h N w
  mem:k∈w.cs
  bound:a<N
  first:get h .gram 13 (a+1) 2=i
  second:get h .gram 13 (w.stalk k+1) 2=j
  last:get h .gram 13 0 1=l

theorem Operands.move (a:Operands H.main book N k a₀ i j j₀) (_c:Low32.Const H.env)
    (same:Dynamic.Same H J):Operands J.main book N k a₀ i j j₀:=by
  have fixed (p x y:Nat):get J.main .gram p x y=get H.main .gram p x y:=by
    unfold get;rw [same.tape]
  have v:WordAudit.Nest.Tabs J.main N book:=by
    refine ⟨⟨?_,?_,?_⟩,a.tabs.sides,(fixed _ _ _).trans a.tabs.count,
      fun i j h=>(fixed _ _ _).trans (a.tabs.key i j h)⟩
    · exact fun _ h=>(fixed _ _ _).trans (a.tabs.all.first _ h)
    · exact fun _ h=>(fixed _ _ _).trans (a.tabs.all.last _ h)
    exact fun _ h _ h'=>(fixed _ _ _).trans (a.tabs.all.bits _ h _ h')
  exact ⟨v,a.mem,a.bound,(fixed _ _ _).trans a.first,
    (fixed _ _ _).trans a.second,(fixed _ _ _).trans a.last⟩

theorem Operands.feed (a:Operands H.main book N k a₀ i j j₀)
    (s:Holds H.env N a₀ p t k):Dynamic.Feed H keys (triple i j j₀):=by
  have one:=Bias.readReg (H:=H) s.one (by decide) (by decide)
  refine .cons ?_ one (.cons ?_ one (.cons ?_ one .nil))
  · intro A f
    have r:=s.stable f
    have z:=a.move s.toConst f
    have sm:Small b (a₀+1):=s.size.small.down a.bound
    have next:Reads A.main A.env (.add (.reg .outer) (.reg .labels)) (a₀+1:Nat):=by
      rw [Int.natCast_add];exact (Reads.reg r.parent).added (.reg r.one) sm
    have d:=readPrice r.toConst 2 (by decide) next
    rw [z.first] at d
    obtain ⟨q,e,lim⟩:=d
    exact ⟨_,e,Nat.le_trans lim (by decide)⟩
  · intro A f
    have r:=s.stable f
    have z:=a.move s.toConst f
    have lo:book.stalk k<N:=by
      have y:=z.tabs.sides _ z.mem
      unfold Books.stalk;split <;>omega
    have sm:Small b (book.stalk k+1):=s.size.small.down lo
    have bu:Reads A.main A.env (pickLive (.reg .old) true) (book.stalk k):=
      Gets.link r.toConst z.tabs (e:=.reg .old) (fun _ _=>Reads.reg r.cut) z.mem true _ (.refl _)
    have next:Reads A.main A.env (.add (pickLive (.reg .old) true) (.reg .labels)) (book.stalk k+1:Nat):=by
      rw [Int.natCast_add];exact bu.added (.reg r.one) sm
    have d:=readPrice r.toConst 2 (by decide) next
    rw [z.second] at d
    obtain ⟨q,e,lim⟩:=d
    exact ⟨_,e,Nat.le_trans lim (by decide)⟩
  intro A f
  have d:=readPrice (s.stable f).toConst 1 (by decide) (show Reads A.main A.env .zero (0:Nat) from Reads.zero)
  rw [(a.move s.toConst f).last] at d
  obtain ⟨q,e,lim⟩:=d
  exact ⟨_,e,Nat.le_trans lim (by decide)⟩

#print axioms keepAt
#print axioms replayAt
#print axioms Operands.feed
end TriggerBit
end Alarm
end WordRAM.Native
namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
  WordForest25 ForestLine.Executable WordRelative WordRelative.Signed
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source WordRadixTrace WordTags 
open PortController (grand)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {a : Sheet F P}
  {b f m r w W : Nat} {H : File b} {σ : State b f}
  {C : Codec F f} {I : InputROM b f} {code : List Code}
  {V : Store} {M : Nat → Int} {dec : Coord→Option Nat}
  {h : Enabled T sc u a} {x : a.line.desk.s.Sender}
  {o y : Nat→Int} {i j k : Nat}


variable {K : Nat} {ls : List Nat} {X Y Z : ParityPrice.Lex P} {α β γ : Nat→Int}


namespace Alarm
open WordClockMin (hgt role both)
open Stitch (Resident)
open Reopen PortChart.Exit.RoundState
variable {L R : ParityPrice.Lex P} {post : Sheet F P}
  {D E : PortLedger.Record} {bill : Bill}

namespace TriggerBit
open WordBootAuxCPU (atPC)
open WordBootGate (save ownEnv captured captureAt)
open WordBootWeightInit (litAt)

open Low32.Chrono.Relay.Wing (Began)
open Low32.Chrono.Tint (Reads load)
open WordBootWeightAbs (compAt)
open WordAudit.Pairs.Build (pickLive Gets)
open Virtual.Feed (peek readPrice)
variable {N p t v a₀ j₀:Nat} {book:Books P} {J:File b}

def branch (hot:Nat):List Code:=keep++Dynamic.generate keys++setUp hot

theorem branchAt (front tail:List Code) (hot:Nat) (pc:Small b (front.length+20))
    (st:Began H.env N a₀ p t r w) (cut:atReg H.env .old k)
    (a:Operands H.main book N k a₀ i j j₀) (sm:Small b m)
    (quote:Quote sc u post X L R)
    (table:TripleTable H V M m r w K)
    (ord:(WordRAM.order r w).filterMap dec=(Ground u).reverse)
    (ok:∀ c n,dec c=some n → n∈Ground u)
    (ai:Resident sc (Ground u) V M dec m i L)
    (aj:Resident sc (Ground u) V M dec m j R)
    (focus:Bias.Focused sc u post V M dec m j₀)
    (max:Small b (3*K)) (room:Room b 3 1 16 w):
    ∃Y q,Run C I (front++branch hot++tail) (atPC σ H front.length)
      (.step (atPC σ Y
        (if Probe.index σ 21≠0 ∧ X= -WordClockMin.o post then hot else front.length+21))) q ∧
      q≤989+233*r+60*w ∧ TripleTable Y V M m r w K ∧ Holds Y.env N a₀ p t k ∧
      Y.main .gram=H.main .gram ∧ Y.main .digit=H.main .digit ∧
      Y.aux .gram=H.aux .gram ∧ Y.aux .digit=H.aux .digit:=by
  let f:=front++keep
  let g:=f++Dynamic.generate keys
  have h1:f.length=front.length+3:=by unfold f;rw [List.length_append];rfl
  have h2:g.length=front.length+16:=by unfold g;rw [List.length_append,h1];rfl
  obtain ⟨A,r₀,ma,ua,bl,wd,ready⟩:=keepAt (C:=C) (I:=I) (σ:=σ) front
    (Dynamic.generate keys++setUp hot++tail) (pc.down (by omega)) st cut
  have args:Operands A.main book N k a₀ i j j₀:=ma.symm ▸ a
  have tb:TripleTable A V M m r w K:=⟨bl,wd,by rw [ua];exact table.aux,
    by rw [ma];exact table.main,table.norm,table.size⟩
  have allow:∀x∈triple i j j₀,x.1<m ∧ x.2.natAbs≤1:=by
    simp only [triple,List.mem_cons,List.not_mem_nil,or_false]
    rintro x (rfl|rfl|rfl)
    · exact ⟨ai.live,by change (1:Int).natAbs≤1;decide⟩
    · exact ⟨aj.live,by change (1:Int).natAbs≤1;decide⟩
    exact ⟨focus.live,by change (1:Int).natAbs≤1;decide⟩
  obtain ⟨B,n,r₁,fee,sam,main,aux⟩:=Dynamic.pack (C:=C) (I:=I) (σ:=σ) f (setUp hot++tail)
    (pc.down (by change f.length+4*3≤_;omega)) ready.toConst sm (st.space.down (by decide))
    (by change 3≤7;decide) (args.feed ready) allow
  obtain ⟨q,r₂,cost⟩:=setUpAt (C:=C) (I:=I) (σ:=σ) g tail hot (pc.down (by omega))
    quote (sam.table tb) (sam.const ready.toConst) ord ok ai aj focus main aux max room
  have hb:=ready.stable sam
  have old:=sam.table tb
  have tt:TripleTable (trim B σ) V M m r w K:=
    ⟨old.br,old.bw,old.aux,old.main,old.norm,old.size⟩
  have slots:Holds (trim B σ).env N a₀ p t k:=
    ⟨⟨hb.one,hb.neg,hb.space⟩,hb.parent,hb.mate,hb.fresh,hb.size,hb.cut⟩
  rw [h1] at r₁
  rw [h2] at r₂
  simp only [branch,g,f,List.append_assoc] at r₀ r₁ r₂ ⊢
  change n≤1+300*3 at fee
  exact ⟨_,_,r₀.append (r₁.append r₂),by omega,tt,slots,
    sam.tape.trans (congrFun ma _),sam.data.trans (congrFun ma _),
    sam.matrix.trans (congrFun ua _),sam.digits.trans (congrFun ua _)⟩

#print axioms branchAt
end TriggerBit
end Alarm
end WordRAM.Native
namespace WordAudit.Schur
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open RebuildRetire (retired shorter)
open ForestLine (Touch)
open ParityBud (schur)
open FiveStore (Store eval)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {X:Frontline F P} {w:Books P}
  {k top N:Nat} {S:Store F} {name:Nat→Nat} {δ:ParityPrice.Lex P}

local notation "d₀" => (Prod.fst (w.link k))
local notation "r₀" => (Prod.snd (w.link k))
local notation "p₀" => parent X w k
local notation "g₀" => gate X w k


open WordRAM WordRAM.Ordinary WordRAM.Native WordRAM.FieldCPU
open ChartNative (Clean code)
open ParityMachine ParityRectRun PortChart
open StencilShearScalar (Preserve)
open StencilRelink (Buffer)
open TensorBlocks (Table)
variable {x:Sheet F P} {t:Table} {b f n ret W D:Nat}


open WordRAM.Native.Low32
open WordRAM.FieldCPU.DonorScan.Deck (Site)
open WordBootGate (save)
open RollCode (pack Tape)
variable {U:Tape F} {ctrl:Ctrl F P} {H:File b}


open Chrono.Tint (Reads load)
open Chrono.Tint.Entry (Primed)
open Flat.Freeze (passage setReg)
open Probe (Lines index)
variable {v j pc:Nat} {ρ:Env b} {h:Mem b} {σ:State b f}
  {I:InputROM b f} {C:Codec F f} {prog:List Native.Code}


open Chrono.Tint.Entry (applyPair Wired)
open BoardCalendar BoardWalk
variable {l:Log F P} {q:Tiles} {pool cells:Nat→Roster} {e p t' d':Nat}
  {xs:Legs} {G:ParityBR.Graph Nat} {out:Book P} 



open WordAudit.Pairs
open WordAudit.Pairs.Build (Half Aim Frame)

open PortChart.Exit.Doorway.Resident (quotation)


open FieldCPU.Arena (Shown pinned)
open WordBootAuxCPU (atPC)
open WordAudit.Pairs.Reply (mixed Entered)
open Chrono.Tint (number)
open Chrono (tracks)
variable {A:Mem b} {tx:WordAudit.Tick F P} {idx:Nat} {front back:List Native.Code}
    {weights:Ix b→Word b}

local notation "Tab" => StencilPort.header t
local notation "Q" => qtile u x k
local notation "X₀" => x.pre.line
local notation "nn" => PortBill.physical u.n
local notation "cut" => List.length (prelude front t)
local notation "amt" => quotation t nn W (List.length (Tiles.units Q))
local notation "image₀" => receiver front back t


local notation "P₀" => parent X₀ x.book k
local notation "G₀" => gate X₀ x.book k
local notation "J₀" => Tiles.mate Q (Tiles.t Q)
local notation "exitPC" => endAt front t

variable {ticket:Pocket F P}


open WordOrbit.Stamp (Patch Birth)
open RebuildMove (bud)
open WordClockMin (hgt role o bid)
variable {B:RebuildLive.State F (ParityPrice.Lex P)} {g r:Nat} {mk:k∈B.w.keys}


open Alarm (Quote Ground ReadyClock)
open Alarm.TriggerBit (Operands Holds branch branchAt)
open WordOrbit.Address (axes)
open Stitch (Resident)
open Virtual.Feed (Credits Slots)
open WordAudit.Clock.Cuts (launch)
open Chrono.Relay.Wing (Began)
variable {m R L K:Nat} {V V':WordRAM.Store} {M M':Nat→Int} {dec:Coord→Option Nat}
    {z y:Sheet F P} {buf₀:Nat→Nat→Int} {arg:Virtual.Feed.Map}
    {ac:Ready sc u x} {de ed:PortLedger.Record} {bill:Bill} {prior:Mem b}

structure Priced (sc:Scalars P) (u:Input F P) (x:Sheet F P) (h:Mem b)
    (V:WordRAM.Store) (M:Nat→Int) (dec:Coord→Option Nat) (m:Nat) (arg:Virtual.Feed.Map) : Prop where
  half:∀i,role x.pre i=.plus→get h .gram 13 (i+1) 2=arg.half i ∧
    Resident sc (Ground u) V M dec (m+1) (arg.half i) (launch sc x.pre i true)
  origin:get h .gram 13 0 1=m

theorem oldPrices (st:Slots prior N m x arg) (credit:Credits sc u z x buf₀ V M dec m arg)
    (rd:Ready sc u x)
    (swept:x.pre.line.desk.s=x.line.desk.s)
    (keep:∀i<N,get h .gram 13 (i+1) 2=get prior .gram 13 (i+1) 2)
    (origin:get h .gram 13 0 1=m)
    (old:∀i<m,V' i=V i ∧ M' i=M i):
    Priced sc u x h V' M' dec m arg:=by
  refine ⟨?_,origin⟩
  intro i r
  have s:role x i=.plus:=by unfold role at r;rw [swept] at r;exact r
  have live:=rd.state.mounted.st.armed.ready.live.live s
  have p:=(credit.sender i s).2.toResident
  have eq:launch sc x.pre i true=launch sc x i true:=by
    unfold WordAudit.Clock.Cuts.launch hgt o;rw [swept]
  rw [eq]
  exact ⟨(keep _ (st.bound _ live).1).trans (st.send _ live s).1,
    Nat.lt_succ_of_lt p.live, by rw [(old _ p.live).2];exact p.main,
    by rw [(old _ p.live).1];exact p.aux⟩

theorem Priced.transfer (a:Priced sc u x prior V M dec m arg)
    (keep:∀i j,get h .gram 13 i j=get prior .gram 13 i j):
    Priced sc u x h V M dec m arg:=
  ⟨fun i s=>⟨(keep _ _).trans (a.half i s).1,(a.half i s).2⟩,(keep _ _).trans a.origin⟩

local notation "d₁" => x.book.stalk k
local notation "a₁" => launch sc x.pre P₀ true
local notation "a₂" => launch sc x.pre (d₁) true

theorem decision (r:Realized sc u x k tx)
    (same:l.desk=(X₀).desk) (event:RoundState.Trigger r.pre.state δ)
    (open₀:RoundState.Release r.pre.state l δ t' d' k ticket)
    (model:WordField.Model X₀ name top S)
    (face:pick v G₀ J₀=BoardCalendar.orient (r.pre.state.mounted.st.shiftBoard δ) k P₀ G₀ J₀ r.sites.mem):
    role x.pre P₀=.plus ∧ role x.pre (d₁)=.plus ∧
    (ticket.result.spent=true ↔ ((v≠0 ∧ edges S name X₀ x.book k) ∧
      (a₁)+(a₂)=δ-o x.pre)):=by
  let st:=r.pre.state.mounted.st
  let B:=st.shiftBoard δ
  let pool₀:=Station.splitPool u x.book k x.routes
  let pair:=BoardCalendar.orient B k P₀ G₀ J₀ r.sites.mem
  let xs₀:=BoardCalendar.itinerary Q B k G₀ P₀ r.sites.mem
  let cells₀:=Station.dictionary X₀ x.book k Q pool₀
  let G₁:=(x.book.tick (X₀).desk (X₀).mark δ).wires ((X₀).desk.bump δ)
  have hand:Station.Cascade (l.before B δ) B k G₀ P₀ r.sites.mem sc δ Q pool₀ pair.1 pair.2
      xs₀ cells₀ G₁ t' d' ticket.result.front.desk.s:=open₀.releasedCascade event same
  have ph:l.desk.s.g.role P₀=.plus:=(testCash hand).1
  have bh:l.desk.s.g.role (d₁)=.plus:=(testCash hand).2.1
  rw [same] at ph bh
  refine ⟨ph,bh,?_⟩
  rw [(settledPatch r open₀).1]
  exact oldTest st r.sites.mem r.sites.pay r.pre.state.mounted.stock.cab model same
    (st.advance event.closed event.timed event.pos) hand face

theorem quoteRows (r:Realized sc u x k tx) (en:Enabled t sc u x)
    (step:Debit ac de y ed bill) (ticks:bill.ticks=1)
    (live:∀i∈axes x.pre,i<N) (slots:Priced sc u x h V M dec m arg)
    (tabs:Nest.Tabs h N x.book) (p:role x.pre P₀=.plus) (d:role x.pre (d₁)=.plus):
    Operands h x.book N k P₀ (arg.half P₀) (arg.half (d₁)) m ∧
      Quote sc u y ((a₁)+(a₂)) (a₁) (a₂) ∧
      Resident sc (Ground u) V M dec (m+1) (arg.half P₀) (a₁) ∧
      Resident sc (Ground u) V M dec (m+1) (arg.half (d₁)) (a₂):=by
  obtain ⟨_,_,trail,s⟩:=Clock.Bind.cleared en step ticks
  have eq:=step.basis.trans trail.structural.2.2.2.2.1.symm
  have vis:=s.1.state.mounted.st.armed.ready.live
  exact ⟨⟨tabs,r.sites.mem,live _ (vis.live p),(slots.half _ p).1,(slots.half _ d).1,slots.origin⟩,
    Alarm.hitQuote s.1 s.2 p d (vis.live d) eq,(slots.half _ p).2,(slots.half _ d).2⟩
#print axioms oldPrices
#print axioms decision
#print axioms quoteRows
end WordAudit.Schur
namespace WordAudit.Schur
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open RebuildRetire (retired shorter)
open ForestLine (Touch)
open ParityBud (schur)
open FiveStore (Store eval)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {X:Frontline F P} {w:Books P}
  {k top N:Nat} {S:Store F} {name:Nat→Nat} {δ:ParityPrice.Lex P}

local notation "d₀" => (Prod.fst (w.link k))
local notation "r₀" => (Prod.snd (w.link k))
local notation "p₀" => parent X w k
local notation "g₀" => gate X w k


open WordRAM WordRAM.Ordinary WordRAM.Native WordRAM.FieldCPU
open ChartNative (Clean code)
open ParityMachine ParityRectRun PortChart
open StencilShearScalar (Preserve)
open StencilRelink (Buffer)
open TensorBlocks (Table)
variable {x:Sheet F P} {t:Table} {b f n ret W D:Nat}


open WordRAM.Native.Low32
open WordRAM.FieldCPU.DonorScan.Deck (Site)
open WordBootGate (save)
open RollCode (pack Tape)
variable {U:Tape F} {ctrl:Ctrl F P} {H:File b}


open Chrono.Tint (Reads load)
open Chrono.Tint.Entry (Primed)
open Flat.Freeze (passage setReg)
open Probe (Lines index)
variable {v j pc:Nat} {ρ:Env b} {h:Mem b} {σ:State b f}
  {I:InputROM b f} {C:Codec F f} {prog:List Native.Code}


open Chrono.Tint.Entry (applyPair Wired)
open BoardCalendar BoardWalk
variable {l:Log F P} {q:Tiles} {pool cells:Nat→Roster} {e p t' d':Nat}
  {xs:Legs} {G:ParityBR.Graph Nat} {out:Book P} 



open WordAudit.Pairs
open WordAudit.Pairs.Build (Half Aim Frame)

open PortChart.Exit.Doorway.Resident (quotation)


open FieldCPU.Arena (Shown pinned)
open WordBootAuxCPU (atPC)
open WordAudit.Pairs.Reply (mixed Entered)
open Chrono.Tint (number)
open Chrono (tracks)
variable {A:Mem b} {tx:WordAudit.Tick F P} {idx:Nat} {front back:List Native.Code}
    {weights:Ix b→Word b}

local notation "Tab" => StencilPort.header t
local notation "Q" => qtile u x k
local notation "X₀" => x.pre.line
local notation "nn" => PortBill.physical u.n
local notation "amt" => quotation t nn W (List.length (Tiles.units Q))
local notation "image₀" => receiver front back t


local notation "P₀" => parent X₀ x.book k
local notation "G₀" => gate X₀ x.book k
local notation "J₀" => Tiles.mate Q (Tiles.t Q)
local notation "exitPC" => endAt front t

variable {ticket:Pocket F P}


open WordOrbit.Stamp (Patch Birth)
open RebuildMove (bud)
open WordClockMin (hgt role o bid)
variable {B:RebuildLive.State F (ParityPrice.Lex P)} {g r:Nat} {mk:k∈B.w.keys}


open Alarm (Quote Ground ReadyClock)
open Alarm.TriggerBit (Operands Holds branch branchAt)
open WordOrbit.Address (axes)
open Stitch (Resident)
open Virtual.Feed (Credits Slots)
open WordAudit.Clock.Cuts (launch)
open Chrono.Relay.Wing (Began)
variable {m R L K:Nat} {V V':WordRAM.Store} {M M':Nat→Int} {dec:Coord→Option Nat}
    {z y:Sheet F P} {buf₀:Nat→Nat→Int} {arg:Virtual.Feed.Map}
    {ac:Ready sc u x} {de ed:PortLedger.Record} {bill:Bill} {prior:Mem b}

def rawExit (front:List Native.Code) (t:Table):Nat:=front.length+(hitSense t).size+1
def beforeBranch (front:List Native.Code) (t:Table):List Native.Code:=
    front++ChartNative.body (hitSense t) front.length++[.ordinary (.jump (rawExit front t))]
def latched (front tail:List Native.Code) (t:Table) (hot:Nat):List Native.Code:=
    beforeBranch front t++branch hot++tail

theorem beforeLength (front:List Native.Code) (t:Table):
    (beforeBranch front t).length=rawExit front t:=by
  simp [beforeBranch,rawExit,ChartNative.body,(hitSense t).length,Nat.add_assoc]

theorem placement (front tail:List Native.Code) (t:Table) (hot:Nat):
    latched front tail t hot=code (hitSense t) front (rawExit front t) (branch hot++tail):=by
  simp only [latched,beforeBranch,ChartNative.code,List.append_assoc,List.cons_append,List.nil_append]

local notation "d₁" => x.book.stalk k
local notation "a₁" => WordAudit.Clock.Cuts.launch sc x.pre P₀ true
local notation "a₂" => WordAudit.Clock.Cuts.launch sc x.pre (d₁) true
variable {hot tip₁:Nat}
local notation "entryPC" => rawExit front t
local notation "allCode" => latched front back t hot

/-- The two signed rows are actual old sender slots; the operand at 13:0:1
    is the newly computed offset. The ordinary controller reads the old
    finite-field matrix. No semantic flag is a program input. -/
theorem triggerAt (r:Realized sc u x k tx) (en:Enabled t sc u x)
    (step:Debit ac de y ed bill) (ticks:bill.ticks=1)
    (same:l.desk=(X₀).desk) (event:RoundState.Trigger r.pre.state δ)
    (open₀:RoundState.Release r.pre.state l δ t' d' k ticket)
    (model:WordField.Model X₀ name top S)
    (ins:Inputs (tape ctrl) X₀ x.book k name)
    (face:pick (ctrl.index 21) G₀ J₀=
      BoardCalendar.orient (r.pre.state.mounted.st.shiftBoard δ) k P₀ G₀ J₀ r.sites.mem)
    (st:Began H.env N P₀ p tip₁ R L) (cut:atReg H.env .old k)
    (live:∀i∈axes x.pre,i<N) (slots:Priced sc u x H.main V M dec m arg)
    (tabs:Nest.Tabs H.main N x.book) (sm:Small b (m+1))
    (table:TripleTable H V M (m+1) R L K)
    (ord:(WordRAM.order R L).filterMap dec=(Ground u).reverse)
    (ok:∀ c n,dec c=some n → n∈Ground u)
    (focus:Bias.Focused sc u y V M dec (m+1) m)
    (timed:x.pre.time sc=some (o x.pre-o y))
    (max:Small b (3*K)) (room:Room b 3 1 16 L)
    (buffer:Buffer t S N W D (tape ctrl)) (cap:N≤64*W*W) (high:top≤N)
    (pre:Start allCode u (jump ctrl front.length) n)
    (fit:entryPC+21≤n) (space:Small b (n+hitPrice t W)):
    ∃(Y:File b) (u':Ctrl F P) (fee:Nat),Native.Run C (env C u weights) allCode
      (state C H (jump ctrl front.length))
      (.step (state C Y (jump u' (if ticket.result.spent then hot else entryPC+21)))) fee ∧
      fee≤hitPrice t W+990+233*R+60*L ∧
      Preserve (tape ctrl) (tape u') ∧ Buffer t S N W D (tape u') ∧
      Start allCode u (jump u' entryPC) (n+hitPrice t W) ∧
      TripleTable Y V M (m+1) R L K ∧ Holds Y.env N P₀ p tip₁ k ∧
      Y.main .gram=H.main .gram ∧ Y.main .digit=H.main .digit ∧
      Y.aux .gram=H.aux .gram ∧ Y.aux .digit=H.aux .digit:=by
  obtain ⟨ph,bh,law⟩:=decision r same event open₀ model face
  obtain ⟨oper,quote,first,second⟩:=quoteRows r en step ticks live slots tabs ph bh
  obtain ⟨a,_,_⟩:=physical r.pre.state.mounted.st r.sites.mem r.sites.pay
    r.pre.state.mounted.stock.cab model high δ
  rw [placement] at pre
  obtain ⟨u',q,path,fee,keep,buf',read,done⟩:=
    rawNative (x:=ctrl) (ret:=entryPC) sc C H weights front (branch hot++back)
      buffer cap ins.ld ins.lr a.row a.col ins.li a.incoming pre (by omega) space
  rw [←placement] at path done
  let τ:=lower b C (jump u' entryPC)
  have test:index τ 21=u'.index 21:=by
    have low:Small b (u'.index 21):=space.down (done.moves.2 21)
    simp only [index,τ,lower,jump,idx_eq (st.space.down (by decide:21≤66)),idx_eq low]
  have bound:Small b ((beforeBranch front t).length+20):=space.down (by rw [beforeLength];omega)
  obtain ⟨Y,s,call,lim,tb,stored,final⟩:=branchAt (C:=C) (I:=env C u weights) (σ:=τ)
    (beforeBranch front t) back hot bound st cut oper sm quote table ord ok first second focus max room
  have tick:x.pre.time sc=some δ:=event.timed
  have eq:δ-o x.pre= -o y:=by
    have z:=Option.some.inj (tick.symm.trans timed)
    grind only
  have cut₀:(index τ 21≠0 ∧ (a₁)+(a₂)= -o y) ↔ ticket.result.spent=true:=by
    rw [law,eq,test,read]
    unfold edges
    split <;> simp_all only [ne_eq,one_ne_zero,not_false_eq_true,true_and,not_true_eq_false,false_and]
  rw [beforeLength] at call
  simp only [cut₀] at call
  exact ⟨Y,u',_,path.append call,by omega,keep,buf',done,tb,stored,final⟩

#print axioms triggerAt
end WordAudit.Schur
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat → Nat} {g : Birth F P}

namespace Relay
open WordOrbit.Parent Double
variable {d e : Nat} {A : Agenda} {oldBook newBook : Book P}

open Ordinary
open WordOrbit.Address (axes)
variable {loss : Option Nat} {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code}

open WordRAM.FieldCPU.ContactSeed.CopyMap (History)
open WordRelative.Source WordOrbit.Stamp.Color
open Tint.Return.Inactive (preserve)
variable {rd:Ready sc u x} {bill:Bill} {D E:PortLedger.Record}


open Salary.Roster.Journal (Shield Placed Settings moduleCode issue)
open Reopen
open PortBill (physical)
open WordBootAuxCPU (atPC)
open ParityUnits WordOrbit.Stamp.Arm
variable {T:TensorBlocks.Table}


namespace Wing
open Salary.Roster.Journal (Keyed keyAt lossWord except)
open WordBootGate (save ownEnv)
variable {R L:Nat} {H A:File b} {rel:Bool}
variable {U:Units g.desk.s.g Nat}

open Alarm.TriggerBit (replay replayAt Holds)
open WordBootWeightAbs (compAt)

/-- A common frame for both outcomes. In the no-fold case the slot is not
    used: zero is a harmless value and no dummy link is overwritten. -/
structure Committed (H Y:File b) (N:Nat) (x y:Sheet F P) (k R L:Nat) (g:Birth F P) (paid:Bool):Prop where
  roster:Placed Y.main y
  table:Index Y.main N y.book
  present:Present Y.main N (axes y)
  prior:Live Y.main N g.desk.s
  history:History Y.main y.book N
  aux:Y.aux=H.aux
  cell:atReg Y.env .ti (if paid then slot x.book (some k) else 0 : Nat)
  bl:atReg Y.env .blocks R
  wi:atReg Y.env .width L
  other:∀a,a≠.gram → Y.main a=H.main a
  rest:∀p,Small b p → p≠2 → p≠5 → p≠7 → p≠8 → p≠14 → ∀j k,get Y.main .gram p j k=get H.main .gram p j k

def chill (dest:Nat):List Code:=[.compute false .terms (.reg .seen),.lit .blk 0]++
    moduleCode++[.ordinary (.jump dest)]

theorem loadedChill (front tail:List Code) (dest:Nat) (room:Small b (front.length+6))
    (step:Debit rd D y E bill) (tr:Tracked u x D) (legal:u.Legal)
    (reach:Reach T sc u x) (reach':Reach T sc u y)
    (s:Placed file.main x) (patch:Patch (F:=F) x.book y.book (some k) none)
    (held:Holds file.env (physical u.n) i j t k)
    (br:atReg file.env .blocks R) (bw:atReg file.env .width L)
    (base:Panel file.main (physical u.n) u x.book (some k) g):
    ∃Y fee,Run codec I (front++chill dest++tail) (atPC σ file front.length)
      (.step (atPC σ Y dest)) fee ∧ fee≤125*physical u.n+5 ∧
      Committed file Y (physical u.n) x y k R L g false:=by
  let two:List Code:=[.compute false .terms (.reg .seen),.lit .blk 0]
  let f:=front++two
  let v:=f++moduleCode
  let A:=save file .terms (physical u.n)
  let B:=save A .blk 0
  have lf:f.length=front.length+2:=by unfold f;rw [List.length_append];rfl
  have lv:v.length=front.length+6:=by unfold v;rw [List.length_append,lf];rfl
  have entry (a:Nat) (h:a<2):=WordBootCell.embedded front two (moduleCode++[.ordinary (.jump dest)]++tail) a h
  have r₀:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=file) (r:=.terms)
    (room.down (show front.length+0≤front.length+6 by omega))
    (entry 0 (by decide)) (var_read held.size) held.size.fit
  have r₁:=WordBootWeightInit.litAt (C:=codec) (I:=I) (σ:=σ) (H:=A) (dst:=.blk)
    (room.down (show front.length+1≤front.length+6 by omega))
    (entry 1 (by decide)) fits_zero
  have armed:Settings B.env (physical u.n) (some k) (none:Option (Birth F P)):=
    ⟨⟨held.one,held.neg,held.space⟩,ownEnv file .terms held.size.fit,held.cut,ownEnv A .blk fits_zero⟩
  obtain ⟨Y,c,r₂,le,sh,z,aux,cell,regs⟩:=issue (C:=codec) (I:=I) (σ:=σ)
    (file:=B) f ([.ordinary (.jump dest)]++tail) (room.down (by omega)) step tr legal reach s patch armed
  have jump:=WordBootAuxCPU.jumpAt (C:=codec) (I:=I) (σ:=σ) (H:=Y) (dest:=dest)
    (pr:=v++[.ordinary (.jump dest)]++tail) (show Small b v.length from lv.symm ▸ room)
    (WordBootCell.embedded v [.ordinary (.jump dest)] tail 0 (by simp))
  have post:=base.keep sh held.space
  have ys:=full step.after
  rw [afterDrop patch] at ys
  have idx:=post.idx.drop patch
  have hist:=Tint.Return.Inactive.unborn step post.his (WordOrbit.Packed.high legal reach').2 post.idx patch
  rw [lf] at r₂
  rw [lv] at jump
  simp only [chill,v,f,two,List.append_assoc] at r₀ r₁ r₂ jump ⊢
  refine ⟨Y,_,.more r₀ (.more r₁ (r₂.append (.one jump))),by omega,
    ⟨z,idx,post.present.same ys.symm,post.live,hist,aux,cell,?_,?_,sh.other,?_⟩⟩
  · unfold atReg;rw [regs _ (by decide) (by decide)];exact br
  · unfold atReg;rw [regs _ (by decide) (by decide)];exact bw
  intro p sp _ n _ _ e i j
  have fit:Small b (WordRAM.idx b j).val:=(WordRAM.idx b j).isLt
  have f':=sh.data _ sp i _ fit e (.inl n)
  have eq:WordRAM.idx b (WordRAM.idx b j).val=WordRAM.idx b j:=Fin.ext (idx_eq fit)
  unfold get at f';rw [eq] at f';exact f'

#print axioms loadedChill
def commit (pos:Nat):List Code:=chill (pos+27)++replay++hot
theorem commitLength (pos:Nat):(commit pos).length=27:=rfl

theorem splitAt (front tail:List Code) (paid:Bool) (room:Small b (front.length+26))
    (step:Debit rd D y E bill) (tr:Tracked u x D) (legal:u.Legal)
    (reach:Reach T sc u x) (reach':Reach T sc u y)
    (s:Placed file.main x)
    (onPay:paid=true→Patch x.book y.book (some k) (some g))
    (onSave:paid=false→Patch (F:=F) x.book y.book (some k) none)
    (sn:Small b (physical u.n+1))
    (held:Holds file.env (physical u.n) g.root j g.tip k)
    (br:atReg file.env .blocks R) (bw:atReg file.env .width L)
    (bud:g.bud=g.tip+1)
    (side:get file.main .gram 8 14 g.root=if g.root∈g.desk.shelf.rows then 0 else 1)
    (tip:Small b (g.tip+2))
    (valid:Double.Valid (physical u.n) g U) (tree:Fork U g.root j g.fork)
    (base:Panel file.main (physical u.n) u x.book (some k) g):
    ∃Y fee,Run codec I (front++commit front.length++tail)
      (atPC σ file (if paid then front.length+7 else front.length))
      (.step (atPC σ Y (front.length+27))) fee ∧ fee≤774*physical u.n+385 ∧
      Committed file Y (physical u.n) x y k R L g paid:=by
  cases paid with
  | false=>
    obtain ⟨Y,c,r,l,end₀⟩:=loadedChill (codec:=codec) (I:=I) (σ:=σ) front
      (replay++hot++tail) (front.length+27) (room.down (by omega))
      step tr legal reach reach' s (onSave rfl) held br bw base
    simp only [commit,List.append_assoc] at r ⊢
    exact ⟨Y,c,r,by omega,end₀⟩
  | true=>
    let f:=front++chill (front.length+27)
    let f₂:=f++replay
    have l:f.length=front.length+7:=by unfold f;rw [List.length_append];rfl
    have l₂:f₂.length=front.length+11:=by unfold f₂;rw [List.length_append,l];rfl
    obtain ⟨A,r,m,a,beg,lost⟩:=replayAt (C:=codec) (I:=I) (σ:=σ) f (hot++tail)
      (room.down (by omega)) held br bw
    have src:Source A g g.root j R L:=⟨beg.blocks,beg.width,beg.left,beg.right,beg.stem,beg.tip,
      beg.toConst,bud,by rw [m];exact side,tip⟩
    obtain ⟨Y,c,r₂,le,z,idx,pres,live,his,aux,cell,bl,wi,oth,fr⟩:=
      loadedHot (codec:=codec) (I:=I) (σ:=σ) f₂ tail (room.down (by omega)) step tr legal reach reach'
        (by rw [m];exact s) (onPay rfl) sn beg.terms lost src valid tree (by rw [m];exact base)
    rw [l] at r
    rw [l₂] at r₂
    simp only [commit,f₂,f,List.append_assoc] at r r₂ ⊢
    rw [m] at oth fr
    exact ⟨Y,_,r.append r₂,by omega,z,idx,pres,live,his,aux.trans a,cell,bl,wi,oth,fr⟩
#print axioms splitAt
end Wing
end Relay
end WordRAM.Native.Low32.Chrono
