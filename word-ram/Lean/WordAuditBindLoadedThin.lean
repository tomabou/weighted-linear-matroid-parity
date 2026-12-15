import WordClockTrigger
import WordAuditPairEvent
import WordAuditLane
import WordBootReplace
import WordAuditPairPosition
import WordClockCalendarAfter
import WordClockCalendarFee
import WordAuditVenue
import WordAuditSweepEngine
import WordSpotReaction
import WordAuditSweepPatch
import WordAuditSweepActual
import WordAuditSweepWarm
import WordAuditFacade
import WordAuditSweepInvoice
import WordAuditSweepForest
import WordClockTransientInstall
import WordClockCarouselGap
import WordAuditBindCap
import WordAuditBindCertified
import WordAuditBindArchive
import WordAuditBindMount
import WordFieldCapRetained
import WordAuditBindInk
import WordClockAtlas
import WordFieldCapFolder
import WordFieldCapKeep
import WordFieldRange
import WordClockCapFund
import WordFieldRosterSides
import WordAuditBindQuoted
import WordGaugeOutputDry
import WordClockMounted
import WordFieldNative
import WordGaugeDirectPosition
set_option linter.unnecessarySeqFocus false
-- WordAuditBindPick.lean
namespace WordAudit.Clock.Bind
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit PortChart.Exit.RoundState.Rotor
open WordRAM WordRAM.Native WordRAM.Ordinary WordRAM.FieldCPU.Repair.Reseat
open Probe (index)
open WordClockMin (task o)
set_option maxHeartbeats 1600000
set_option maxRecDepth 6600
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f:Nat} {sc:Scalars P} {u:Input F P}
  {x y:Sheet F P} {D E:PortLedger.Record} {v:Ready sc u x}
  {g:Bill} {r:WordAudit.Tick F P} {δ:ParityPrice.Lex P} {σ:State b f}

def Outcome (sc:Scalars P) (u:Input F P) (x y:Sheet F P) (g:Bill) (r:WordAudit.Tick F P)
    (σ:State b f) (δ:ParityPrice.Lex P):Prop:=
  (index σ 31=0 ∧ g.releases=0 ∧ r=bare x ∧ y=x.pre.shift δ) ∨
  (index σ 31=1 ∧ g.releases=1 ∧ r.key=some (index σ 30,δ) ∧
    Pairs.Realized sc u x (index σ 30) r)

theorem picked (paid:Debit v D y E g) (tick:g.ticks=1) (issued:Issued u x g D E r)
    (sel:Selected sc x.pre σ δ):
    Outcome sc u x y g r σ (o x.pre+δ):=by
  obtain ⟨timed,shape⟩:=sel
  have cancel (a b:ParityPrice.Lex P) (h:a+a=b+b):a=b:=by grind
  have diag (a:ParityPrice.Lex P) (h:a<a):False:=by grind
  cases e:paid.event with
  | edit | join | rise=>contradiction
  | @pulse w closed trail clean pay=>
    have eq:=Option.some.inj (pay.event.timed.symm.trans timed)
    subst w
    unfold Outcome
    split at shape
    · left
      rcases issued.origin with ⟨eq,_⟩|⟨_,_,_,off,_⟩
      · exact ⟨shape.1,rfl,eq,rfl⟩
      contradiction
    exact False.elim (pay.notMature shape.2.2.2.2)
  | @release w l q t d k E' closed trail clean same names evt cap old fee=>
    have eq:=Option.some.inj (evt.timed.symm.trans timed)
    subst w
    unfold Outcome
    split at shape
    · exact False.elim (diag _ (shape.2.2 _ cap))
    right
    rcases issued.origin with ⟨_,off⟩|⟨l',w',rfl,_,won,tied,_⟩
    · contradiction
    have ix:=Option.some.inj (shape.2.2.1.symm.trans won)
    have amt:=cancel _ _ (Option.some.inj (cap.symm.trans tied))
    subst l'
    subst w'
    exact ⟨shape.1,rfl,rfl,Pairs.realize paid issued rfl⟩
#print axioms picked
end WordAudit.Clock.Bind
-- WordAuditBindFork.lean
namespace WordAudit.Clock.Bind
open WordRAM WordRAM.Native WordRAM.Ordinary WordRAM.Native.Low32 Lean.Grind
open WordBootAuxCPU (atPC)
open WordBootGate (captureAt save captured ownEnv)
open Probe (Lines index)
set_option maxHeartbeats 1100000
set_option maxRecDepth 6300
set_option linter.unusedSectionVars false
variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {b f pc skip N q d k m r w K:Nat}
  {C:Codec F f} {I:InputROM b f} {σ τ:State b f} {H Y:File b} {prog:List Code}
  {V:Store} {M:Nat→Int}

def fork (skip:Nat):List Code:=
  [.capture .ti (.reg 31),.branch (.reg .ti) .zero skip,.ordinary (.mov (.reg 14) (.reg 30))]

def noted (σ:State b f) (H:File b):File b:=save H .ti (index σ 31)

theorem unspoiled (σ:State b f) (bank:TripleTable H V M m r w K)
    (here:Origin.ReadyAt H m) (lit:Const H.env):
    TripleTable (noted σ H) V M m r w K ∧ Origin.ReadyAt (noted σ H) m ∧ Const (noted σ H).env:=
  ⟨⟨bank.br,bank.bw,bank.aux,bank.main,bank.norm,bank.size⟩,
   ⟨here.top,here.blk,here.dig⟩,lit.one,lit.neg,lit.space⟩

theorem dispatch (L:Lines b pc (fork skip) prog) (pos:σ.pc.val=pc):
    Run C I prog ⟨σ,H⟩ (.step (atPC σ (noted σ H) (if index σ 31=0 then skip else pc+2))) 9:=by
  have sm:Small b (pc+3):=L.cap
  have a:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.ti) (a:=.reg 31)
    (sm.down (show pc≤pc+3 by omega)) (L.line 0 (show 0<3 by decide))
  have e:Eval (noted σ H).main (noted σ H).env (.reg .ti) (index σ 31) 1:=
    var_read (ownEnv H .ti (captured σ (.reg 31)))
  have j:=Pairs.Lane.branchAt (C:=C) (I:=I) (σ:=σ) (H:=noted σ H) (z:=skip)
    (sm.down (show pc+1≤pc+3 by omega)) (L.line 1 (show 1<3 by decide)) e Eval.zero
  have eq:atPC σ H pc=⟨σ,H⟩:=by
    have h:idx b pc=σ.pc:=Fin.ext ((idx_eq (sm.down (by omega))).trans pos.symm)
    simp only [atPC,go,h]
  rw [←eq]
  simp only [Int.natCast_nonneg,not_lt_of_ge,Int.natCast_eq_zero,Int.le_refl,false_or,and_true] at j
  exact .more a (.one j)

theorem toRelease (L:Lines b pc (fork skip) prog) (pos:σ.pc.val=pc) (bit:index σ 31=1):
    Run C I prog ⟨σ,H⟩ (.step (atPC (WordBootReplace.move σ 14 30) (noted σ H) (pc+3))) 10:=by
  have a:=dispatch (C:=C) (I:=I) (H:=H) L pos
  rw [ite_eq_right (by omega)] at a
  have sm:Small b (pc+3):=L.cap
  have j:=WordBootReplace.step_move (C:=C) (I:=I) (σ:=σ) (H:=noted σ H) (a:=14) (c:=30)
    (sm.down (show pc+2≤pc+3 by omega)) (L.line 2 (show 2<3 by decide))
  exact a.append (.one j)
#print axioms dispatch
#print axioms toRelease
end WordAudit.Clock.Bind
-- WordAuditBindPrimeKey.lean
namespace WordAudit.Clock.Bind
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit PortChart.Exit.RoundState.Rotor
open WordRAM WordRAM.Native WordRAM.Ordinary WordRAM.FieldCPU.Repair.Reseat
open WordBootAuxCPU (atPC)
open Probe (index Lines)
open StencilPort (header)
open WordRAM.FieldCPU (Start Seal.kept)
open WordRAM.FieldCPU.Arena (Shown pinned)
open WordAudit.Foreign.Weave (OnHeader positions positioned runwayCost cacheCost)
open PortController (grand)
open StencilRelink (Buffer)
open PortBill (physical)
open RollCode (pack Tape)
set_option maxHeartbeats 1600000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f N W D n pc skip i j:Nat} {sc:Scalars P} {u:Input F P}
  {x y:Sheet F P} {σ τ:State b f} {C:Codec F f} {I:InputROM b f}
  {tab:TensorBlocks.Table} {H:File b} {B:Ctrl F P} {X:Tape F} {S:FiveStore.Store F} {prog:List Code}

def carryKey (σ:State b f) (p:Nat):State b f:=go (WordBootReplace.move σ 14 30) p

theorem readKey (σ:State b f) (p:Nat):index (carryKey σ p) 14=index σ 30:=
  WordBootReplace.move_read σ 14 30

theorem preserveKey (σ:State b f) (p:Nat) (cap:Small b 14) (si:Small b i) (ne:i≠14):
    index (carryKey σ p) i=index σ i:=
  WordBootReplace.move_other σ (c:=30) cap si ne

theorem inTape (pre:Start prog u (pack B X j) n) (cap:Small b n) (si:Small b i)
    (eq:Ordinary.lower b C (pack B X j)=σ):index σ i=X.ix i:=by
  rw [←eq]
  have val:Small b (X.ix i):=cap.down (pre.moves.2 i)
  change (idx b (X.ix (idx b i).val)).val=X.ix i
  rw [idx_eq si,idx_eq val]

structure Primed (C:Codec F f) (B:Ctrl F P) (t:TensorBlocks.Table) (D N:Nat)
    (u:Input F P) (X:Tape F) (n k:Nat) (σ:State b f):Prop where
  shown:Shown C B t N D X σ n
  live:OnHeader σ X D N
  known:index σ (D+63*N)=u.g
  dims:index σ (D+63*N+1)=ParityPriceDigits.count u
  parent:index σ 14=k

theorem primeKey (pre:Start prog u (pack B X j) n) (cap:Small b n)
    (eq:Ordinary.lower b C (pack B X j)=σ) (scale:WordRAM.FieldCPU.Seal.kept D N u X)
    (high:D+64*N≤X.ix (header tab+1)) (lo:26<header tab) (large:header tab≤D)
    (positive:2≤N) (p:Nat):
    Primed C B tab D N u X n (index σ 30) (carryKey σ p):=by
  have bound:X.ix (header tab+1)≤n:=pre.moves.2 _
  have small:Small b 14:=cap.down (by omega)
  have keep (i:Nat) (si:Small b i) (ne:i≠14):index (carryKey σ p) i=X.ix i:=
    (preserveKey σ p small si ne).trans (inTape pre cap si eq)
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,readKey σ p⟩
  · intro i si h
    exact keep i si (by unfold FieldCPU.Arena.pinned at h;omega)
  · rw [←eq];rfl
  · rw [←eq];rfl
  · intro i si
    by_cases e:i=14
    · subst i
      rw [readKey,inTape pre cap (cap.down (by omega)) eq]
      exact pre.moves.2 _
    rw [keep i si e]
    exact pre.moves.2 _
  · intro i a b
    exact keep i (cap.down (by omega)) (by omega)
  · exact (keep _ (cap.down (by omega)) (by omega)).trans scale.1
  · exact (keep _ (cap.down (by omega)) (by omega)).trans scale.2

theorem riseKey (site:At pc (fork skip) prog) (pos:σ.pc.val=pc)
    (fit:pc+3≤n) (pre:Start prog u (pack B X j) n) (cap:Small b n)
    (eq:Ordinary.lower b C (pack B X j)=σ) (scale:WordRAM.FieldCPU.Seal.kept D N u X)
    (high:D+64*N≤X.ix (header tab+1)) (lo:26<header tab) (large:header tab≤D)
    (positive:2≤N) (live:index σ 31=1):
    Run C I prog ⟨σ,H⟩ (.step ⟨carryKey σ (pc+3),noted σ H⟩) 10 ∧
    Primed C B tab D N u X n (index σ 30) (carryKey σ (pc+3)) ∧
    (carryKey σ (pc+3)).pc.val=pc+3:=
  ⟨toRelease (site.lines (n:=3) rfl (cap.down fit)) pos live,
   primeKey pre cap eq scale high lo large positive _,idx_eq (cap.down fit)⟩

#print axioms riseKey
end WordAudit.Clock.Bind
-- WordAuditBindEquip.lean
namespace WordAudit.Clock.Bind
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit PortChart.Exit.RoundState.Rotor
open WordRAM WordRAM.Native WordRAM.Ordinary WordRAM.FieldCPU.Repair.Reseat
open WordBootAuxCPU (atPC)
open Probe (index Lines)
open StencilPort (header)
open WordRAM.FieldCPU (Start Seal.kept)
open WordRAM.FieldCPU.Arena (Shown pinned)
open WordAudit.Foreign.Weave (OnHeader positions positioned runwayCost cacheCost)
open PortController (grand)
open StencilRelink (Buffer)
open PortBill (physical)
open RollCode (pack Tape)
set_option maxHeartbeats 1600000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f N W D n pc skip i j:Nat} {sc:Scalars P} {u:Input F P}
  {x y:Sheet F P} {σ τ:State b f} {C:Codec F f} {I:InputROM b f}
  {tab:TensorBlocks.Table} {H:File b} {B:Ctrl F P} {X:Tape F} {S:FiveStore.Store F} {prog:List Code}


open Pairs.Build (Arms)
local notation "N₀" => physical (Input.n u)
local notation "Tab" => header tab

theorem equipped (v:Primed C B tab D N₀ u X n i σ)
    (buf:Buffer tab S N₀ W D X)
    (legal:u.Legal) (even:u.m%2=0)
    (narrow:27≤X.ix (Tab+1))
    (L:At pc (positions Tab pc) prog) (start:σ.pc.val=pc)
    (fits:pc+(positions Tab pc).length≤n)
    (sm:Small b (n+cacheCost N₀+runwayCost N₀)) (headerSmall:Small b (Tab+5))
    (wide:Small b 66):
    ∃τ Y fee,Run C I prog ⟨σ,H⟩ (.step (atPC τ Y (pc+(positions Tab pc).length))) fee ∧
      fee≤cacheCost N₀+runwayCost N₀+11 ∧ index τ 19=N₀ ∧ index τ 26=D+60*N₀ ∧
      Shown C B tab N₀ D X τ (n+cacheCost N₀+runwayCost N₀) ∧
      (∀i,Small b i→27≤i→index τ i=index σ i) ∧
      Arms Y.env N₀ i (grand u) ∧ Y.main=H.main ∧ Y.aux=H.aux:=
  positioned v.shown buf v.parent legal even v.known v.dims narrow
    (L.lines (n:=(positions Tab pc).length) rfl (sm.down (by omega))) start sm headerSmall wide

theorem readyRestore (v:Primed C B tab D N₀ u X n i σ)
    (r:Shown C B tab N₀ D X τ j)
    (h:∀i,Small b i→(i=14 ∨ 27≤i)→index τ i=index σ i)
    (range:27≤D) (pos:0<N₀) (sm:Small b (D+64*N₀)):
    Primed C B tab D N₀ u X j i τ:=by
  refine ⟨r,?_,?_,?_,?_⟩
  · intro i a b
    exact (h _ (sm.down (by omega)) (by omega)).trans (v.live i a b)
  · exact (h _ (sm.down (by omega)) (by omega)).trans v.known
  · exact (h _ (sm.down (by omega)) (by omega)).trans v.dims
  · exact (h _ (sm.down (by omega)) (by omega)).trans v.parent

#print axioms equipped
end WordAudit.Clock.Bind
-- WordAuditBindPacket.lean
namespace WordAudit.Clock.Bind
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6500
variable {b f pc n D N i j k:Nat} {s t u:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}


open WordRAM.Native.Low32
open WordBootAuxCPU (atPC)
open Lean.Grind ForestLine.Executable ParityCode
variable {h:Nat} {P:Type} [IntModule P] [LE P] [DecidableLE P] {r:Frontline F P}
  {U:File b} {δ α β:State b f} {name:Nat→Nat} 


open Agenda (shift)
open WordRAM.Native.Low32.Deck (Given Result Colors)
open Pane (address)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]



variable {m:Nat}

open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open WordClockMin (task)
open Agenda Agenda.Shelf
open RollCode (Tape)
open PortChart.Exit PortChart.Exit.RoundState.Rotor
variable {X:Tape F} {x:Sheet F P} {g:Nat}


open Agenda.Carousel
open WordRAM.FieldCPU
open WordRAM.Native.Alarm (ReadyClock)
open PortController (grand)
open ParityPrice
open Native.Virtual.Feed (Quoted rows)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter (Large.receipt)
open Native.Virtual (vector prices)
variable {V:Store} {M:Nat→Int} {K l t₀ w h₀:Nat} {L₀ R₀:Nat→Nat}
  {u₀:Input F P} {sc:Scalars P} {A:Virtual.Feed.Map} {mapping:Coord→Option Nat} {H₀:File b}
local notation "s₀" => Agenda.shift D N

open WordRAM.FieldCPU.Repair.Reseat (At)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter
variable {Y:File b} {limit:Nat}
local notation "num₀" => WordRAM.Native.Virtual.Feed.rows s₀ N
local notation "vv" => vector V L₀ R₀
local notation "mm" => prices M L₀ R₀


open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Grid)

open StencilPort (header)
variable {tab:TensorBlocks.Table}


open PortBill (physical)


open RollCode (pack)
open StencilStartup (directory)
open WordRAM.FieldCPU.Repair.Reseat (Dock seedHeap)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full (startAt)
open StencilRelink (Buffer)
open WordAudit.Clock.Cap (Engine)
variable {a:RollKernel.Recipe .rect (2*k) (4*k+1)}
 {B:Ctrl F P} {top p:Nat} {S:FiveStore.Store F}

open WordRelative WordOrbit
open WordRAM.FieldCPU.Repair.Reseat
open WordBootWiredImage (clockStart Tail)
open FieldCPU.Gauss (high arena)
variable {J:PortChart.Job F P} {weights:Ix b→Word b}
    {y:Sheet F P} {L G:PortLedger.Record} {bill:Bill} {ac:Ready sc J.u x}
    {send₀ end₀:Nat→Nat} {ex:Joined.Exits} {resume halt alt terminal done:Nat}
    {tail₀:Tail} {init extra back front:List Code}

local notation "sz₃" => physical (Input.n (PortChart.Job.u J))
local notation "D₃" => arena (RollKernel.Recipe.tab a) J
local notation "sh₃" => Agenda.shift D₃ sz₃
local notation "num₃" => WordRAM.Native.Virtual.Feed.rows sh₃ sz₃
local notation "head₃" => header (RollKernel.Recipe.tab a)


open Fine (schedule missFee)
open Native.Alarm (Ground)
open WordAudit (blockWidth blockCount)
open Repair.Reseat.SeedStage.Full (roomAt)


variable {before after:Nat}
local notation "wg" => FiveBound.width (Input.n (PortChart.Job.u J))

open Consult.Track.Flow (Flags)
open Consult.Track.Flow.Grow (Standing)
open Reentry (ReadyFile)
open Bias.Pay.Cycle (headCode Rooted)
open Consult.Cross (Weak)
open FieldCPU.Gift.Restore (highWidth highRows)
open Consult (Display)
open WordOrbit.Address (axes)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter.Large (fetchTag)
variable {Q:WordRAM.Native.Consult.Roster.Slots} {D₀:Nat→Nat}
  {pc₁ rise meet:Nat}
local notation "rh₄" => highRows (PortChart.Job.u J)
local notation "wh₄" => highWidth (PortChart.Job.u J)
local notation "finish₄" => Send.closedPc a (Send.probePc (RollKernel.Recipe.tab a) pc₁)

variable {K₁:Nat} {skip n₁:Nat} {r:WordAudit.Tick F P} {Z:File b} {cell:Tape F} {U:Store}
    {M₁:Nat→Int} {tx:FiveStore.Store F}
local notation "dc₄" => Consult.Track.Flow.Grow.digits (PortChart.Job.u J)

/-- Actual clock output on the pre-activation bank. No mask or answer is assumed in this packet. -/
structure Clocked (a:RollKernel.Recipe .rect (2*k) (4*k+1)) (C:Codec F f) (prog:List Code)
    (J:PortChart.Job F P) (sc:Scalars P) (x y:Sheet F P) (B:Ctrl F P)
    (name sender endpoint:Nat→Nat) (top m K n p:Nat)
    (V U:Store) (M M₁:Nat→Int) (S:FiveStore.Store F)
    (X:Tape F) (σ:State b f) (H:File b):Prop where
  pos:σ.pc.val=p
  boot:Start prog J.u (pack B X p) n
  lower:Ordinary.lower b C (pack B X p)=σ
  atlas:Atlas σ (arena a.tab J) J.N (grand J.u)
  cell:Buffer a.tab S J.N (FiveBound.width J.u.n) (arena a.tab J) X
  field:WordField.Model x.pre.line name top S
  dir:Pane.Directory b n (arena a.tab J) J.N X x.line name
  hdr:high J≤X.ix ((header a.tab)+1)
  vault:Seal.kept (arena a.tab J) J.N J.u X
  small:top≤J.N
  surf:Surface H.main J.N x name
  bids:Supply H.main J.N x sender endpoint
  price:TripleTable H U M₁ (m+1) (highRows J.u) (highWidth J.u) K
  base:Origin.ReadyAt H (m+1)
  co:Const H.env
  source:get H.main .gram 13 0 1=m
  focus:Bias.Focused sc J.u y U M₁ (Consult.Track.Flow.Grow.digits J.u) (m+1) m
  live:Stitch.Resident sc (Ground J.u) U M₁ (Consult.Track.Flow.Grow.digits J.u) (m+1) m (WordClockMin.o y)
  old:∀l<m,U l=V l ∧ M₁ l=M l
  sel:Selected sc x.pre σ (-WordClockMin.o y)

theorem Clocked.dispatchAt (rdy:Clocked a C prog J sc x y B name send₀ end₀ top m K n pc V U M M₁ tx cell σ H)
    (pr:Debit ac L y G bill) (tick:bill.ticks=1) (iss:Issued J.u x bill L G r)
    (hdr:J.header=head₃) (site:At pc (fork skip) prog) (fit:pc+3≤n)
    (landing:skip≤n) (cap:Small b n):
    let Y:=noted σ H
    let val:=WordClockMin.o x.pre+ -WordClockMin.o y
    Y.main=H.main ∧ Y.aux=H.aux ∧
    TripleTable Y U M₁ (m+1) rh₄ wh₄ K ∧ Origin.ReadyAt Y (m+1) ∧ Const Y.env ∧
    ((index σ 31=0 ∧ bill.releases=0 ∧ r=bare x ∧ y=x.pre.shift val ∧
      Run C I prog ⟨σ,H⟩ (.step (FieldCPU.state C Y (pack B cell skip))) 9 ∧
      Start prog J.u (pack B cell skip) n ∧
      Atlas (Ordinary.lower b C (pack B cell skip)) D₃ sz₃ (grand J.u)) ∨
     (index σ 31=1 ∧ bill.releases=1 ∧ r.key=some (index σ 30,val) ∧
      Pairs.Realized sc J.u x (index σ 30) r ∧
      Run C I prog ⟨σ,H⟩ (.step ⟨carryKey σ (pc+3),Y⟩) 10 ∧
      Primed C B a.tab D₃ sz₃ J.u cell n (index σ 30) (carryKey σ (pc+3)) ∧
      (carryKey σ (pc+3)).pc.val=pc+3)):=by
  intro Y val
  obtain ⟨price,base,co⟩:=unspoiled σ rdy.price rdy.base rdy.co
  refine ⟨rfl,rfl,price,base,co,?_⟩
  rcases picked pr tick iss rdy.sel with ⟨bit,no,key,act⟩|⟨bit,yes,key,got⟩
  · left
    have p:=dispatch (C:=C) (I:=I) (H:=H) (site.lines (n:=3) rfl (cap.down fit)) rdy.pos
    rw [ite_eq_left bit] at p
    have e:atPC σ Y skip=FieldCPU.state C Y (pack B cell skip):=by rw [←rdy.lower];rfl
    rw [e] at p
    exact ⟨bit,no,key,act,p,⟨⟨landing,rdy.boot.moves.2⟩,rdy.boot.prog,rdy.boot.rows,
      rdy.boot.pairs,rdy.boot.columns⟩,rdy.atlas.keep (by intro i _ _;rw [←rdy.lower];rfl)⟩
  right
  have bound:=WordAudit.Foreign.Weave.gap J hdr
  have low:=StencilQuiet.low a.tab
  have hi:=rdy.hdr
  have addr:D₃=head₃+8+3*sz₃:=rfl
  have pos:128≤sz₃:=(WordAudit.Foreign.Weave.scale_ok J).1
  change D₃+96*sz₃≤high J at bound
  exact ⟨bit,yes,key,got,riseKey site rdy.pos fit rdy.boot cap rdy.lower rdy.vault
    (by omega) low (by omega) (by omega) bit⟩

#print axioms Clocked.dispatchAt
end WordAudit.Clock.Bind
-- WordAuditSweepSurface.lean
namespace WordAudit.Sweep.Forest
open Lean.Grind ParityCode ParityPrice ParityMachine ParityRectRun
open ForestLine.Executable PortChart.Exit
open WordRAM WordRAM.Native WordRAM.Native.Low32 WordRAM.Ordinary
open Chrono.Tint (Reads load)
open RollCode (Tape pack)
open WordRAM.FieldCPU (state)
open WordRAM.FieldCPU.DonorScan.Deck (Site)
open WordBootGate (save)
open WordAudit.Pairs.Build (at8)
open WordAudit.Schur (field)
open WordWide (lit)
open Ingest (bit inc)
open Sweeper (Visit Pass lane)
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f N D B n pc r i j k m d:Nat} {X:Tape F} {ctrl:Ctrl F P} {H J:File b} {e:Expr}
  {h u₀:Mem b} {ρ:Env b}
  {C:Codec F f} {I:InputROM b f} {prog:List Native.Code}
  {u:Input F P} {sc:Scalars P} {s:Frontline F P} {w:Books P}
  {name:Nat→Nat} {xs ys zs path seen:List Nat}

open WordAudit.Foreign.Weave
open WordOrbit.Address (axes)
open PortChart.Exit.RoundState.Rotor
variable {x:Sheet F P}

theorem Patch.surface (p:Patch u₀ h) (c:Small b 66) (a:Ready sc u x)
    (e:Surface u₀ N x name) (lim:∀i∈axes x,i<N): Surface h N x name:=by
  have v:=e.ledger.tabs a lim e.keys
  refine ⟨⟨⟨?_,?_,?_⟩,?_,?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · intro j mj
    exact (p.gr 2 (c.down (by decide)) j (v.sm mj) (.inl (by decide)) 0).trans (v.all.first _ mj)
  · intro j mj
    exact (p.gr 2 (c.down (by decide)) j (v.sm mj) (.inl (by decide)) 1).trans (v.all.last _ mj)
  · intro j mj i mi
    exact (p.gr 7 (c.down (by decide)) j (v.sm mj) (.inl (by decide)) _).trans (v.all.bits _ mj _ mi)
  · intro i lt
    exact (p.eq c 3 (by decide) i).trans (e.ledger.active i lt)
  · intro i mi
    exact ⟨(p.eq c 12 (by decide) _).trans (e.ledger.view i mi).inv,
      (p.eq c 13 (by decide) _).trans (e.ledger.view i mi).fwd,
      (p.eq c 14 (by decide) _).trans (e.ledger.view i mi).row⟩
  · intro j mj i mi
    exact (p.gr 15 (c.down (by decide)) j (v.sm mj) (.inl (by decide)) _).trans
      (e.ledger.route j mj i mi)
  · exact (p.gr 5 (c.down (by decide)) 0 small_zero (.inl (by decide)) _).trans v.count
  · intro i lt
    exact (p.gr 14 (c.down (by decide)) 2 (c.down (by decide)) (.inl (by decide)) _).trans
      (e.keys.2 i lt)
  · intro i mi;exact (p.eq c 0 (by decide) _).trans (e.blocks i mi)
  intro i mi;exact (p.eq c 19 (by decide) _).trans (e.gates i mi)

#print axioms Patch.surface
end WordAudit.Sweep.Forest
-- WordAuditSweepDirectory.lean
namespace WordAudit.Sweep.Forest
open Lean.Grind ParityCode ParityPrice ParityMachine ParityRectRun
open ForestLine.Executable PortChart.Exit
open WordRAM WordRAM.Native WordRAM.Native.Low32 WordRAM.Ordinary
open Chrono.Tint (Reads load)
open RollCode (Tape pack)
open WordRAM.FieldCPU (state)
open WordRAM.FieldCPU.DonorScan.Deck (Site)
open WordBootGate (save)
open WordAudit.Pairs.Build (at8)
open WordAudit.Schur (field)
open WordWide (lit)
open Ingest (bit inc)
open Sweeper (Visit Pass lane)
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f N D B n pc r i j k m d:Nat} {X:Tape F} {ctrl:Ctrl F P} {H J:File b} {e:Expr}
  {h u₀:Mem b} {ρ:Env b}
  {C:Codec F f} {I:InputROM b f} {prog:List Native.Code}
  {u:Input F P} {sc:Scalars P} {s:Frontline F P} {w:Books P}
  {name:Nat→Nat} {xs ys zs path seen:List Nat}

open WordAudit.Foreign.Weave
open WordOrbit.Address (axes)
open PortChart.Exit.RoundState.Rotor
variable {x:Sheet F P}

variable {Y:Tape F} {top:Nat}

theorem directory (a:Pane.Directory b B D N X s name)
    (transfer:∀i,D+11*N≤i→i<D+16*N→Y.ix i=X.ix i)
    (lim:∀i∈s.desk.shelf.axes,i<N) (sz:s.width≤N) (fit:top≤N)
    (idx:WordField.Indexed s name top):Pane.Directory b B D N Y s name:=by
  refine ⟨a.lo,a.hi,a.cap,?_,?_,?_,?_⟩
  · intro i mi
    have h:=a.hdr _ mi
    have lo:=idx.lt i mi
    refine ⟨h.base,h.endAt,h.cap,?_,?_,?_,h.limit⟩
    · rw [transfer _ (by unfold Pane.address;omega) (by unfold Pane.address;omega)]
      exact h.block
    · rw [transfer _ (by unfold Pane.address;omega) (by unfold Pane.address;omega)]
      exact h.row
    rw [transfer _ (by unfold Pane.address;omega) (by unfold Pane.address;omega)]
    exact h.label
  · intro z lt miss
    rw [transfer _ (by unfold Pane.address;omega) (by unfold Pane.address;omega)]
    exact a.absent _ lt miss
  · intro i mi
    have hi:=lim i mi
    rw [transfer _ (by unfold Pane.key;omega) (by unfold Pane.key;omega)]
    exact a.ptr _ mi
  intro j i e
  have hi: j<s.width:=(List.getElem?_eq_some_iff.mp e).choose
  rw [transfer _ (by unfold Pane.order;omega) (by unfold Pane.order;omega)]
  exact a.list _ _ e

#print axioms directory
end WordAudit.Sweep.Forest
-- WordAuditSweepRestore.lean
namespace WordAudit.Sweep.Seed
open Lean.Grind ParityCode ParityMachine ParityRectRun
open WordRAM WordRAM.Native WordRAM.Native.Low32 WordRAM.Ordinary
open RollCode (Tape pack setI)
open WordRAM.FieldCPU (state Start env)
open StencilRelink (Buffer Frame)
open StencilPort (header)
open StencilCode (Atom Runs straight after act iterate)
set_option maxHeartbeats 1400000
set_option maxRecDepth 7300
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f N D B n pc r i j k:Nat} {X Y:Tape F} {ctrl:Ctrl F P} {H J:File b}
  {C:Codec F f} {I:InputROM b f} {prog:List Native.Code}
  {tab:TensorBlocks.Table} {S:FiveStore.Store F} {w:Nat} {u:Input F P} {sc:Scalars P}

open WordRAM.FieldCPU.Arena (pinned preserve)
open WordRAM.FieldCPU.Trie (Full spare outside)
variable {stop:Nat} {weights:Ix b→Word b}

open ForestLine.Executable PortChart.Exit
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {x:RoundState.Rotor.Sheet F P} {top:Nat} {name:Nat→Nat}

open WordAudit.Foreign.Weave
open WordRAM.FieldCPU.Gauss (arena high)
open PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Chronicle
open PortLedger (Record)
open PortChart (Job)
variable {buf:Nat→Nat→Int} {job:Job F P} {d:Record} {z:Sheet F P}
  {T:FiveStore.Store F} {Z:Tape F}

structure Across (N D:Nat) (X Y:Tape F) : Prop where
  bound:∀i,D≤i→(i<D+60*N ∨ D+62*N≤i)→Y.ix i=X.ix i
  fixed:∀i,i<7∨i=9∨i=26→Y.ix i=X.ix i

theorem ready (c:Setup tab job b X S B w sc z x buf name d top)
    (model:WordField.Model x.line name top S) (track:Tracked job.u x d)
    (pre:Retain job.N (arena tab job) X Z) (fr:Frame tab job.N (arena tab job) Z Y)
    (hold:FixedTape (arena tab job) Z Y) (len:x.line.width≤job.N)
    (buffer:Buffer tab T job.N w (arena tab job) Y):
    Setup tab job b Y T B w sc z x buf name d top ∧ Across job.N (arena tab job) X Y:=by
  have hv:=StencilQuiet.low tab
  have low:=StencilShearOne.big c.buffer
  have eq:Across job.N (arena tab job) X Y:=by
    refine ⟨?_,?_⟩
    · intro i m p
      exact (hold.eq _ (by omega)).trans (pre.keep _ (by omega) (by omega) p)
    intro i q
    exact (hold.eq _ (by omega)).trans (pre.keep _ (by omega) (by omega) (by omega))
  have hi:high job≤Y.ix (StencilPort.header tab+1):=by
    have free:=c.buffer.live.free
    have apart:=c.buffer.live.apart
    have ptr:=c.buffer.ptr
    refine Nat.le_trans ?_ fr.base
    rw [pre.keep _ (by omega) (by omega) (by omega)]
    exact c.placed
  have fit:top≤job.N:=by have:=c.topOK.bound track;have:=(scale_ok job).2.2;omega
  exact ⟨⟨c.metaEq,hi,buffer,c.bank,c.pin,c.orig,c.topOK,
     Forest.directory c.dir (fun i lo up=>eq.bound i (by omega) (by omega))
       c.lim len fit model.toIndexed,c.labels,c.lim,c.ids⟩,eq⟩

#print axioms ready
end WordAudit.Sweep.Seed
-- WordAuditSweepDirect.lean
namespace WordAudit.Sweep.Seed
open Lean.Grind ParityCode ParityMachine ParityRectRun
open WordRAM WordRAM.Native WordRAM.Native.Low32 WordRAM.Ordinary
open RollCode (Tape pack setI)
open WordRAM.FieldCPU (state Start env)
open StencilRelink (Buffer Frame)
open StencilPort (header)
open StencilCode (Atom Runs straight after act iterate)
set_option maxHeartbeats 1400000
set_option maxRecDepth 7300
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f N D B n pc r i j k:Nat} {X Y:Tape F} {ctrl:Ctrl F P} {H J:File b}
  {C:Codec F f} {I:InputROM b f} {prog:List Native.Code}
  {tab:TensorBlocks.Table} {S:FiveStore.Store F} {w:Nat} {u:Input F P} {sc:Scalars P}

open WordRAM.FieldCPU.Arena (pinned preserve)
open WordRAM.FieldCPU.Trie (Full spare outside)
variable {stop:Nat} {weights:Ix b→Word b}

open ForestLine.Executable PortChart.Exit
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {x:RoundState.Rotor.Sheet F P} {top:Nat} {name:Nat→Nat}

def total (tab:TensorBlocks.Table) (w N:Nat):=
  316+N*(76+wage tab w N)

theorem direct (C:Codec F f) (weights:Ix b→Word b)
    (loc:Layout b tab pc stop prog) (atEnd:stop≤n)
    (place:span tab (nextPc tab pc+3+24)≤n)
    (boot:Start prog u (pack ctrl X pc) n)
    (sp:Small b (n+work N+x.line.width*StencilShearOne.fee tab w))
    (buf:Buffer tab S N w D X) (room:D+62*N≤X.ix (StencilPort.header tab+1))
    (width:N≤64*w*w) (fit:top≤N)
    (a:Installed H.main N x.line name) (active:Chrono.Present H.main N x.line.desk.shelf.axes)
    (model:WordField.Model x.line name top S)
    (r:RoundState.Rotor.Ready sc u x) (idle:x.line.next=none) (off:x.line.desk.meet=none):
    ∃Y T J k xs,Run C (env C u weights) prog (state C H (pack ctrl X pc))
      (.step (state C J (pack ctrl Y stop))) k ∧ k≤total tab w N ∧
      Rig prog tab b stop (n+work N+x.line.width*StencilShearOne.fee tab w)
        w N D (D+60*N) x.line.width top ctrl u x.pre.line name Y T J ∧
      WordField.Counted w S T (WordField.code F name (Sweeper.deck x.line xs)) 0 (2*x.line.width) ∧
      (∃Z,Retain N D X Z ∧ Frame tab N D Z Y ∧ FixedTape D Z Y) ∧
      Forest.Patch H.main J.main ∧ J.aux=H.aux ∧ xs.Pairwise (Canonical.before x.line) ∧
      xs.Perm x.line.desk.shelf.axes ∧ x.line.width≤N:=by
  have nn:=Nat.lt_of_lt_of_le buf.live.positive buf.live.narrow
  have low:=StencilShearOne.big buf
  have edge:X.ix (StencilPort.header tab+1)≤n:=boot.moves.2 _
  have cap:nextPc tab pc+3+24+64≤n:=by
    simp only [span,call,Bool.false_eq_true,ite_false] at place
    omega
  obtain ⟨Z,j,run,le,start,cache,held,dim,disk⟩:=warm sc C weights H loc.link boot
    (sp.down (by omega)) (by omega) buf room (by omega)
  let A:=initialized H N
  obtain ⟨setupRun,c,t⟩:=setup (C:=C) (I:=env C u weights) (ctrl:=ctrl) (H:=H)
    loc.reg (sp.down (by omega)) dim (sp.down (by omega))
  have lim:Limits tab (nextPc tab pc+3+24) (n+work N) w N D (D+60*N) top:=
    ⟨fit,by omega,by omega,by omega,width⟩
  have next:=stepPC (ret:=nextPc tab pc+3) (j:=0) start (by omega)
  obtain ⟨Y,T,J,k,xs,run₂,bill,out,paid,fr,fix,patch,aux,topo,perm,len⟩:=
    Sweep.execute (H:=A) C weights loc.plan lim (by omega) next sp a active c t model disk cache r idle off
  refine ⟨Y,T,J,_,xs,run.append (setupRun.append run₂),?_,out,paid,⟨Z,held,fr,fix⟩,
    patch,aux,topo,perm,len⟩
  have v:=invoice (tab:=tab) N buf.live.positive len
  unfold work at le
  unfold total
  rw [Nat.mul_add]
  omega

#print axioms direct
end WordAudit.Sweep.Seed
-- WordAuditSweepLand.lean
namespace WordAudit.Sweep.Seed
open Lean.Grind ParityCode ParityMachine ParityRectRun
open WordRAM WordRAM.Native WordRAM.Native.Low32 WordRAM.Ordinary
open RollCode (Tape pack setI)
open WordRAM.FieldCPU (state Start env)
open StencilRelink (Buffer Frame)
open StencilPort (header)
open StencilCode (Atom Runs straight after act iterate)
set_option maxHeartbeats 1400000
set_option maxRecDepth 7300
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f N D B n pc r i j k:Nat} {X Y:Tape F} {ctrl:Ctrl F P} {H J:File b}
  {C:Codec F f} {I:InputROM b f} {prog:List Native.Code}
  {tab:TensorBlocks.Table} {S:FiveStore.Store F} {w:Nat} {u:Input F P} {sc:Scalars P}

open WordRAM.FieldCPU.Arena (pinned preserve)
open WordRAM.FieldCPU.Trie (Full spare outside)
variable {stop:Nat} {weights:Ix b→Word b}

open ForestLine.Executable PortChart.Exit
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {x:RoundState.Rotor.Sheet F P} {top:Nat} {name:Nat→Nat}

open WordAudit.Foreign.Weave
open WordRAM.FieldCPU.Gauss (arena high)
open PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Chronicle
open PortLedger (Record)
open PortChart (Job)
variable {buf:Nat→Nat→Int} {job:Job F P} {d:Record} {z:Sheet F P}
  {T:FiveStore.Store F} {Z:Tape F}


open WordRAM.Native.Low32.Chrono (tracks)
open WordRAM.Native.Low32.Chrono.Tint (number)
local notation "nd" => PortChart.Job.N job
local notation "ptr₀" => arena tab job

structure Meta (h:Mem b) (N:Nat) (x:Sheet F P) (name:Nat→Nat) : Prop where
  surface:Surface h N x name
  live:Chrono.Relay.Live h N x.line.desk.s
  marks:Chrono.Tint.Marker.Stored h x.line
  plus:positive h x.line
  old:tracks h 0 N (number x.line.desk)

theorem Meta.install {h:Mem b} (m:Meta h N x name)
    (lim:∀i∈x.line.desk.shelf.axes,i<N):Installed h N x.line name:=
  ofSurface m.surface m.live m.marks m.plus lim

theorem Meta.stay {h a:Mem b} (m:Meta h N x name)
    (lim:∀i∈x.line.desk.shelf.axes,i<N) (c:Small b 66)
    (r:Ready sc u x) (p:Forest.Patch h a):Meta a N x name:=by
  have keep:=p.retain c (m.install lim)
  refine ⟨p.surface c r m.surface lim,keep.live,keep.keys,keep.plus,?_⟩
  intro i hi;exact (p.eq c 0 (by decide) _).trans (m.old i hi)

theorem land (C:Codec F f) (weights:Ix b→Word b)
    (loc:Layout b tab pc stop prog) (atEnd:stop≤n)
    (place:span tab (nextPc tab pc+3+24)≤n)
    (boot:Start prog job.u (pack ctrl X pc) n) (sp:Small b (n+work nd+x.line.width*StencilShearOne.fee tab w))
    (c:Setup tab job b X S B w sc z x buf name d top)
    (track:Tracked job.u x d) (width:nd≤64*w*w)
    (m:Meta H.main nd x name) (model:WordField.Model x.line name top S)
    (r:Ready sc job.u x) (idle:x.line.next=none) (off:x.line.desk.meet=none):
    ∃Y T J k xs,Run C (env C job.u weights) prog (state C H (pack ctrl X pc))
      (.step (state C J (pack ctrl Y stop))) k ∧ k≤total tab w nd ∧
      Start prog job.u (pack ctrl Y stop) (n+work nd+x.line.width*StencilShearOne.fee tab w) ∧
      Setup tab job b Y T B w sc z x buf name d top ∧
      Meta J.main nd x name ∧ WordField.Model x.pre.line name top T ∧
      Across nd ptr₀ X Y ∧ Forest.Patch H.main J.main ∧ J.aux=H.aux ∧
      WordField.Counted w S T (WordField.code F name (Sweeper.deck x.line xs)) 0 (2*x.line.width) ∧
      xs.Pairwise (Canonical.before x.line) ∧ xs.Perm x.line.desk.shelf.axes ∧ x.line.width≤nd:=by
  have h:=gap job c.metaEq
  have ⟨a1,a2,a3⟩:=scale_ok job
  have cut:=c.placed
  have cap:X.ix (StencilPort.header tab+1)≤n:=boot.moves.2 _
  have fit:top≤nd:=by have:=c.topOK.bound track;omega
  obtain ⟨Y,T,J,k,xs,path,amt,rig,count,⟨Z,h₀,h₁,h₂⟩,patch,aux,topo,perm,len⟩:=
    direct C weights loc atEnd place boot sp c.buffer (by omega) width fit
      (m.install c.lim) m.surface.ledger.active model r idle off
  obtain ⟨setup',same⟩:=ready c model track h₀ h₁ h₂ len rig.buf
  exact ⟨Y,T,J,k,xs,path,amt,rig.start,setup',m.stay c.lim (sp.down (by omega)) r patch,
    rig.model,same,patch,aux,count,topo,perm,len⟩

#print axioms Meta.stay
#print axioms land
end WordAudit.Sweep.Seed
-- WordAuditSweepPocket.lean
namespace WordAudit.Sweep.Pocket
open Lean.Grind ParityCode ParityPrice ParityMachine ParityRectRun
open ForestLine.Executable PortChart.Exit
open WordRAM WordRAM.Native WordRAM.Native.Low32 WordRAM.Ordinary
open Chrono.Tint (Reads load)
open RollCode (Tape pack)
open WordRAM.FieldCPU (state)
open WordRAM.FieldCPU.DonorScan.Deck (Site)
open WordBootGate (save)
open WordAudit.Pairs.Build (at8)
open WordAudit.Schur (field)
open WordWide (lit)
open Ingest (bit inc)
open Sweeper (Visit Pass lane)
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f N D B n pc r i j k m d:Nat} {X:Tape F} {ctrl:Ctrl F P} {H J:File b} {e:Expr}
  {h u₀:Mem b} {ρ:Env b}
  {C:Codec F f} {I:InputROM b f} {prog:List Native.Code}
  {u:Input F P} {sc:Scalars P} {s:Frontline F P} {w:Books P}
  {name:Nat→Nat} {xs ys zs path seen:List Nat}


open WordAudit.Sweep.Forest (modify passage command)
variable {w₀:Nat}

def key (k:Nat) (v:Reg):Cmd:=.store .gram (lit 29) .zero (lit k) (.reg v)
def read (k:Nat):Expr:=.load .gram (lit 29) .zero (lit k)
def keep:List Native.Code:=[.execute false (key 0 .blocks),.execute false (key 1 .width),
  .execute false (key 2 .hit)]
def recall:List Native.Code:=[.compute false .blocks (read 0),.compute false .width (read 1),
  .compute false .hit (read 2)]

def deposit (h:Mem b) (r w n:Nat):Mem b:=
  WordRAM.put (WordRAM.put (WordRAM.put h .gram 29 0 0 r) .gram 29 0 1 w) .gram 29 0 2 n

structure Stored (h:Mem b) (r w n:Nat):Prop where
  first:get h .gram 29 0 0=r
  next:get h .gram 29 0 1=w
  last:get h .gram 29 0 2=n

structure On (H:File b) (r w n:Nat):Prop where
  first:atReg H.env .blocks r
  next:atReg H.env .width w
  last:atReg H.env .hit n

theorem values (c:Small b 66) (a:On H r w₀ n):Stored (deposit H.main r w₀ n) r w₀ n:=by
  have s:=c.down (show 29≤66 by decide)
  have t:=c.down (show 1≤66 by decide)
  have u:=c.down (show 2≤66 by decide)
  constructor
  · simp only [deposit,read_put _ _ _ s small_zero small_zero _ _ _ (nat_fits a.last.small),
      read_put _ _ _ s small_zero small_zero _ _ _ (nat_fits a.next.small),
      read_put _ _ _ s small_zero small_zero _ _ _ (nat_fits a.first.small)];simp
  · simp only [deposit,read_put _ _ _ s small_zero t _ _ _ (nat_fits a.last.small),
      read_put _ _ _ s small_zero t _ _ _ (nat_fits a.next.small)];simp
  · simp only [deposit,read_put _ _ _ s small_zero u _ _ _ (nat_fits a.last.small)];simp

theorem stash {v:Reg} (sp:Small b pc) (op:Node prog pc (.execute false (key k v)))
    (c:Const H.env) (l:k≤2) (a:atReg H.env v i):
    passage C I prog ctrl X pc H (pc+1) (modify H (WordRAM.put H.main .gram 29 0 k i)) 70:=by
  exact (command sp op (.store (c.literal _ (by decide)) .zero
      (c.literal _ (by omega)) (var_read a))).le (by omega)

theorem run (C:Codec F f) (I:InputROM b f) (loc:Site prog b pc keep)
    (c:Const H.env) (a:On H r w₀ n):
    passage C I prog ctrl X pc H (pc+3) (modify H (deposit H.main r w₀ n)) 210 ∧
      Chrono.Frame H.main (deposit H.main r w₀ n) 29 0 ∧
      Stored (deposit H.main r w₀ n) r w₀ n:=by
  have bnd:Small b (pc+3):=loc.cap
  let J:=modify H (WordRAM.put H.main .gram 29 0 0 r)
  let K:=modify J (WordRAM.put J.main .gram 29 0 1 w₀)
  have p:passage C I prog ctrl X pc H (pc+1) J 70:=
    stash (k:=0) (v:=.blocks) (bnd.down (by omega)) (loc.line 0 (show 0<3 by decide)) c (by decide) a.first
  have q:passage C I prog ctrl X (pc+1) J (pc+2) K 70:=
    stash (k:=1) (v:=.width) (bnd.down (by omega)) (loc.line 1 (show 1<3 by decide)) c (by decide) a.next
  have t:passage C I prog ctrl X (pc+2) K (pc+3) (modify H (deposit H.main r w₀ n)) 70:=
    stash (k:=2) (v:=.hit) (bnd.down (by omega)) (loc.line 2 (show 2<3 by decide)) c (by decide) a.last
  exact ⟨p.trans (q.trans t),((Chrono.Frame.id.put _ _).put _ _).put _ _,values c.space a⟩

#print axioms run
end WordAudit.Sweep.Pocket
-- WordAuditSweepPlate.lean
namespace WordAudit.Sweep.Pocket
open Lean.Grind ParityCode ParityPrice ParityMachine ParityRectRun
open ForestLine.Executable PortChart.Exit
open WordRAM WordRAM.Native WordRAM.Native.Low32 WordRAM.Ordinary
open Chrono.Tint (Reads load)
open RollCode (Tape pack)
open WordRAM.FieldCPU (state)
open WordRAM.FieldCPU.DonorScan.Deck (Site)
open WordBootGate (save)
open WordAudit.Pairs.Build (at8)
open WordAudit.Schur (field)
open WordWide (lit)
open Ingest (bit inc)
open Sweeper (Visit Pass lane)
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f N D B n pc r i j k m d:Nat} {X:Tape F} {ctrl:Ctrl F P} {H J:File b} {e:Expr}
  {h u₀:Mem b} {ρ:Env b}
  {C:Codec F f} {I:InputROM b f} {prog:List Native.Code}
  {u:Input F P} {sc:Scalars P} {s:Frontline F P} {w:Books P}
  {name:Nat→Nat} {xs ys zs path seen:List Nat}

open WordAudit.Foreign.Weave
open WordOrbit.Address (axes)
open PortChart.Exit.RoundState.Rotor
variable {x:Sheet F P}


open WordAudit.Sweep.Seed (Meta)

structure Protected (h a:Mem b):Prop where
  gr:∀x,Small b x→∀y,Small b y→x≠29→(x≠8∨y<30∨33<y)→∀z,get a .gram x y z=get h .gram x y z
  other:∀j,j≠.gram→a j=h j

theorem Protected.eq (a:Protected u₀ h) (c:Small b 66) (d:Nat) (m:d<30) (i:Nat):
    get h .gram 8 d i=get u₀ .gram 8 d i:=
  a.gr 8 (c.down (by decide)) d (c.down (by omega)) (by decide) (by omega) i

theorem Protected.enter (a:Chrono.Frame u₀ h 29 0):Protected u₀ h:=
  ⟨fun x sx y sy diff _ i=>a.gr x sx y sy (.inl diff) i,a.other⟩

theorem Protected.step {g:Mem b} (a:Protected u₀ h) (p:Forest.Patch h g):Protected u₀ g:=
  ⟨fun x sx y sy d e i=>(p.gr x sx y sy e i).trans (a.gr x sx y sy d e i),
    fun j d=>(p.other j d).trans (a.other j d)⟩

theorem Protected.surface (p:Protected u₀ h) (c:Small b 66) (a:Ready sc u x)
    (e:Surface u₀ N x name) (lim:∀i∈axes x,i<N): Surface h N x name:=by
  have v:=e.ledger.tabs a lim e.keys
  refine ⟨⟨⟨?_,?_,?_⟩,?_,?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · intro j mj
    exact (p.gr 2 (c.down (by decide)) j (v.sm mj) (by decide) (.inl (by decide)) 0).trans (v.all.first _ mj)
  · intro j mj
    exact (p.gr 2 (c.down (by decide)) j (v.sm mj) (by decide) (.inl (by decide)) 1).trans (v.all.last _ mj)
  · intro j mj i mi
    exact (p.gr 7 (c.down (by decide)) j (v.sm mj) (by decide) (.inl (by decide)) _).trans (v.all.bits _ mj _ mi)
  · intro i lt
    exact (p.eq c 3 (by decide) i).trans (e.ledger.active i lt)
  · intro i mi
    exact ⟨(p.eq c 12 (by decide) _).trans (e.ledger.view i mi).inv,
      (p.eq c 13 (by decide) _).trans (e.ledger.view i mi).fwd,
      (p.eq c 14 (by decide) _).trans (e.ledger.view i mi).row⟩
  · intro j mj i mi
    exact (p.gr 15 (c.down (by decide)) j (v.sm mj) (by decide) (.inl (by decide)) _).trans
      (e.ledger.route j mj i mi)
  · exact (p.gr 5 (c.down (by decide)) 0 small_zero (by decide) (.inl (by decide)) _).trans v.count
  · intro i lt
    exact (p.gr 14 (c.down (by decide)) 2 (c.down (by decide)) (by decide) (.inl (by decide)) _).trans
      (e.keys.2 i lt)
  · intro i mi;exact (p.eq c 0 (by decide) _).trans (e.blocks i mi)
  intro i mi;exact (p.eq c 19 (by decide) _).trans (e.gates i mi)


theorem Protected.stay (p:Protected u₀ h) (c:Small b 66) (a:Ready sc u x)
    (e:Meta u₀ N x name) (lim:∀i∈axes x,i<N): Meta h N x name:=by
  have key:Chrono.Relay.parent h=Chrono.Relay.parent u₀:=by
    funext k;unfold Chrono.Relay.parent Chrono.Relay.key
    rw [p.eq c 4 (by decide)]
  refine ⟨p.surface c a e.surface lim,⟨?_,?_,e.live.room⟩,?_,?_,?_⟩
  · intro k m;rw [p.eq c 4 (by decide)];exact e.live.toTable _ m
  · rw [key];exact e.live.valid
  · intro i m;rw [p.eq c 18 (by decide)];exact e.marks i m
  · intro i m;rw [p.eq c 15 (by decide)];exact e.plus i m
  intro i m;rw [p.eq c 0 (by decide)];exact e.old i m

#print axioms Protected.stay
end WordAudit.Sweep.Pocket
-- WordAuditSweepRecall.lean
namespace WordAudit.Sweep.Pocket
open Lean.Grind ParityCode ParityPrice ParityMachine ParityRectRun
open ForestLine.Executable PortChart.Exit
open WordRAM WordRAM.Native WordRAM.Native.Low32 WordRAM.Ordinary
open Chrono.Tint (Reads load)
open RollCode (Tape pack)
open WordRAM.FieldCPU (state)
open WordRAM.FieldCPU.DonorScan.Deck (Site)
open WordBootGate (save)
open WordAudit.Pairs.Build (at8)
open WordAudit.Schur (field)
open WordWide (lit)
open Ingest (bit inc)
open Sweeper (Visit Pass lane)
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f N D B n pc r i j k m d:Nat} {X:Tape F} {ctrl:Ctrl F P} {H J:File b} {e:Expr}
  {h u₀:Mem b} {ρ:Env b}
  {C:Codec F f} {I:InputROM b f} {prog:List Native.Code}
  {u:Input F P} {sc:Scalars P} {s:Frontline F P} {w:Books P}
  {name:Nat→Nat} {xs ys zs path seen:List Nat}


open WordAudit.Sweep.Forest (modify passage command)
variable {w₀:Nat}


def recovered (H:File b) (r w n:Nat):=save (save (save H .blocks r) .width w) .hit n

theorem loadKey (c:Const H.env) (l:k≤2) (g:get H.main .gram 29 0 k=i):
    Reads H.main H.env (read k) i:=by
  have ok:Reads H.main H.env (read k) (get H.main .gram 29 0 k):=by
    refine .raw (.load (c.literal _ (by decide)) .zero (c.literal _ (by omega))) ?_
    clear g;revert k;decide
  rw [g] at ok;exact ok

theorem words (C:Codec F f) (I:InputROM b f) (loc:Site prog b pc recall)
    (c:Const H.env) (a:Stored H.main r w₀ n):
    passage C I prog ctrl X pc H (pc+3) (recovered H r w₀ n) 210 ∧
      On (recovered H r w₀ n) r w₀ n ∧ Const (recovered H r w₀ n).env:=by
  have bnd:Small b (pc+3):=loc.cap
  let J:=save H .blocks r
  let K:=save J .width w₀
  have c₁:Const J.env:=⟨c.one,c.neg,c.space⟩
  have c₂:Const K.env:=⟨c.one,c.neg,c.space⟩
  have p:passage C I prog ctrl X pc H (pc+1) J (load (read 0)+2):=
    setSigned (dst:=.blocks) (bnd.down (by omega)) (loc.line 0 (show 0<3 by decide))
      (loadKey c (by decide) a.first)
  have q:passage C I prog ctrl X (pc+1) J (pc+2) K (load (read 1)+2):=
    setSigned (dst:=.width) (bnd.down (by omega)) (loc.line 1 (show 1<3 by decide))
      (loadKey c₁ (by decide) a.next)
  have t:passage C I prog ctrl X (pc+2) K (pc+3) (recovered H r w₀ n) (load (read 2)+2):=
    setSigned (dst:=.hit) (bnd.down (by omega)) (loc.line 2 (show 2<3 by decide))
      (loadKey c₂ (by decide) a.last)
  have s:Small b r:=by
    change WordRAM.Fits b (r:Int)
    rw [←a.first];exact Subtype.property _
  have v:Small b w₀:=by
    change WordRAM.Fits b (w₀:Int)
    rw [←a.next];exact Subtype.property _
  have u:Small b n:=by
    change WordRAM.Fits b (n:Int)
    rw [←a.last];exact Subtype.property _
  have first:atReg J.env .blocks r:=one_bound s
  have next:atReg K.env .width w₀:=one_bound v
  exact ⟨(p.trans (q.trans t)).le (by decide),⟨first,next,one_bound u⟩,c.one,c.neg,c.space⟩

#print axioms words
end WordAudit.Sweep.Pocket
-- WordAuditSweepClock.lean
namespace WordAudit.Sweep.Seed
open Lean.Grind ParityCode ParityMachine ParityRectRun
open WordRAM WordRAM.Native WordRAM.Native.Low32 WordRAM.Ordinary
open RollCode (Tape pack setI)
open WordRAM.FieldCPU (state Start env)
open StencilRelink (Buffer Frame)
open StencilPort (header)
open StencilCode (Atom Runs straight after act iterate)
set_option maxHeartbeats 1400000
set_option maxRecDepth 7300
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f N D B n pc r i j k:Nat} {X Y:Tape F} {ctrl:Ctrl F P} {H J:File b}
  {C:Codec F f} {I:InputROM b f} {prog:List Native.Code}
  {tab:TensorBlocks.Table} {S:FiveStore.Store F} {w:Nat} {u:Input F P} {sc:Scalars P}

open WordRAM.FieldCPU.Arena (pinned preserve)
open WordRAM.FieldCPU.Trie (Full spare outside)
variable {stop:Nat} {weights:Ix b→Word b}

open ForestLine.Executable PortChart.Exit
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {x:RoundState.Rotor.Sheet F P} {top:Nat} {name:Nat→Nat}

open WordAudit.Foreign.Weave
open WordRAM.FieldCPU.Gauss (arena high)
open PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Chronicle
open PortLedger (Record)
open PortChart (Job)
variable {buf:Nat→Nat→Int} {job:Job F P} {d:Record} {z:Sheet F P}
  {T:FiveStore.Store F} {Z:Tape F}


open WordRAM.Native.Low32.Chrono (tracks)
open WordRAM.Native.Low32.Chrono.Tint (number)
local notation "nd" => PortChart.Job.N job
local notation "ptr₀" => arena tab job


open WordRAM.FieldCPU.DonorScan.Deck (Site)
open WordAudit.Sweep.Pocket
variable {w₀ r₀ a₀:Nat}

structure Section (b:Nat) (tab:TensorBlocks.Table) (pc stop:Nat) (prog:List Native.Code):Prop where
  before:Site prog b pc Pocket.keep
  go:Layout b tab (pc+3) stop prog
  afterward:Site prog b stop recall

theorem clock (C:Codec F f) (weights:Ix b→Word b)
    (loc:Section b tab pc stop prog) (atEnd:stop+3≤n)
    (place:span tab (nextPc tab (pc+3)+3+24)≤n) (first:pc+3≤n)
    (boot:Start prog job.u (pack ctrl X pc) n) (sp:Small b (n+work nd+x.line.width*StencilShearOne.fee tab w))
    (c:Setup tab job b X S B w sc z x buf name d top)
    (track:Tracked job.u x d) (width:nd≤64*w*w)
    (m:Meta H.main nd x name) (model:WordField.Model x.line name top S)
    (r:Ready sc job.u x) (idle:x.line.next=none) (off:x.line.desk.meet=none)
    (co:Const H.env) (on₀:On H r₀ w₀ a₀):
    ∃Y T J k,Run C (env C job.u weights) prog (state C H (pack ctrl X pc))
      (.step (state C J (pack ctrl Y (stop+3)))) k ∧ k≤total tab w nd+420 ∧
      Start prog job.u (pack ctrl Y (stop+3)) (n+work nd+x.line.width*StencilShearOne.fee tab w) ∧
      Setup tab job b Y T B w sc z x buf name d top ∧
      Meta J.main nd x name ∧ WordField.Model x.pre.line name top T ∧
      Across nd ptr₀ X Y ∧ Protected H.main J.main ∧ J.aux=H.aux ∧
      On J r₀ w₀ a₀ ∧ Const J.env ∧ x.line.width≤nd:=by
  have h:=gap job c.metaEq
  have ⟨a1,a2,a3⟩:=scale_ok job
  have cut:=c.placed
  have cap:X.ix (StencilPort.header tab+1)≤n:=boot.moves.2 _
  have fit:top≤nd:=by have:=c.topOK.bound track;omega
  obtain ⟨⟨i,opening,fee₁⟩,fr,key⟩:=Pocket.run (ctrl:=ctrl) (X:=X) C (env C job.u weights)
    loc.before co on₀
  let A:=Forest.modify H (deposit H.main r₀ w₀ a₀)
  have mid:Meta A.main nd x name:=(Protected.enter fr).stay co.space r m c.lim
  have next:=stepPC (ret:=pc+3) (j:=0) boot (by omega)
  obtain ⟨Y,T,J,k,xs,path,amt,rig,count,⟨Z,h₀,h₁,h₂⟩,patch,aux,topo,perm,len⟩:=
    direct (H:=A) C weights loc.go (by omega) place next sp c.buffer (by omega) width fit
      (mid.install c.lim) mid.surface.ledger.active model r idle off
  have saved:=patch.gr 29 (co.space.down (by decide)) 0 small_zero (.inl (by decide))
  have slot:Stored J.main r₀ w₀ a₀:=
    ⟨(saved _).trans key.first,(saved _).trans key.next,(saved _).trans key.last⟩
  obtain ⟨⟨l,closing,fee₂⟩,on₁,co₁⟩:=words (ctrl:=ctrl) (X:=Y) C (env C job.u weights)
    loc.afterward rig.cue.toConst slot
  obtain ⟨setup',same⟩:=ready c model track h₀ h₁ h₂ len rig.buf
  exact ⟨Y,T,recovered J r₀ w₀ a₀,_,opening.append (path.append closing),by omega,
    stepPC (ret:=stop+3) (j:=0) (n:=n+work nd+x.line.width*StencilShearOne.fee tab w) rig.start (Nat.le_trans atEnd (by omega)),setup',mid.stay c.lim co.space r patch,rig.model,same,
    (Protected.enter fr).step patch,aux,on₁,co₁,len⟩

#print axioms clock
end WordAudit.Sweep.Seed
-- WordAuditBindSweep.lean
namespace WordAudit.Clock.Bind
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6500
variable {b f pc n D N i j k:Nat} {s t u:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}


open WordRAM.Native.Low32
open WordBootAuxCPU (atPC)
open Lean.Grind ForestLine.Executable ParityCode
variable {h:Nat} {P:Type} [IntModule P] [LE P] [DecidableLE P] {r:Frontline F P}
  {U:File b} {δ α β:State b f} {name:Nat→Nat} 


open Agenda (shift)
open WordRAM.Native.Low32.Deck (Given Result Colors)
open Pane (address)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]



variable {m:Nat}

open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open WordClockMin (task)
open Agenda Agenda.Shelf
open RollCode (Tape)
open PortChart.Exit PortChart.Exit.RoundState.Rotor
variable {X:Tape F} {x:Sheet F P} {g:Nat}


open Agenda.Carousel
open WordRAM.FieldCPU
open WordRAM.Native.Alarm (ReadyClock)
open PortController (grand)
open ParityPrice
open Native.Virtual.Feed (Quoted rows)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter (Large.receipt)
open Native.Virtual (vector prices)
variable {V:Store} {M:Nat→Int} {K l t₀ w h₀:Nat} {L₀ R₀:Nat→Nat}
  {u₀:Input F P} {sc:Scalars P} {A:Virtual.Feed.Map} {mapping:Coord→Option Nat} {H₀:File b}
local notation "s₀" => Agenda.shift D N

open WordRAM.FieldCPU.Repair.Reseat (At)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter
variable {Y:File b} {limit:Nat}
local notation "num₀" => WordRAM.Native.Virtual.Feed.rows s₀ N
local notation "vv" => vector V L₀ R₀
local notation "mm" => prices M L₀ R₀


open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Grid)

open StencilPort (header)

variable {tab:TensorBlocks.Table}


open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open PortBill (physical)


open RollCode (pack)
open StencilStartup (directory)
open WordRAM.FieldCPU.Repair.Reseat (Dock seedHeap)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full (startAt)

open StencilRelink (Buffer)
open WordAudit.Clock.Cap (Engine)
variable {a:RollKernel.Recipe .rect (2*k) (4*k+1)}
 {B:Ctrl F P} {top p:Nat} {S:FiveStore.Store F}
local notation "sz₁" => physical (Input.n u₀)
local notation "D₁" => directory (RollKernel.Recipe.tab a) (Input.n u₀)
local notation "sh₁" => Agenda.shift D₁ sz₁
local notation "num₁" => WordRAM.Native.Virtual.Feed.rows sh₁ sz₁
local notation "head₁" => header (RollKernel.Recipe.tab a)




open WordAudit.Sweep WordAudit.Sweep.Pocket WordAudit.Sweep.Seed
open WordRAM.Native.Low32.Ingest (dir)
variable {send₀ end₀:Nat→Nat}

theorem routed (s:Supply H.main N x send₀ end₀) (r:Ready sc u₀ x)
    (fr:Protected H.main Y.main) (v:Meta Y.main N x name) (sq:Small b 66)
    (room:Small b N):
    Supply Y.main N x send₀ end₀:=by
  refine ⟨⟨?_,?_,v.surface.keys.2,v.surface.keys.1⟩,?_,v.old,v.surface.ledger.index,s.room,s.bound,s.count,?_,?_⟩
  · intro i m
    rw [fr.gr 14 (sq.down (by decide)) 0 (sq.down (by decide)) (by decide) (by decide),s.journal.left _ m]
  · intro i m
    rw [fr.gr 14 (sq.down (by decide)) 1 (sq.down (by decide)) (by decide) (by decide),s.journal.right _ m]
  · obtain ⟨v,r,q⟩:=s.view
    refine ⟨v,?_,q⟩
    intro i m
    exact ⟨(fr.eq sq 15 (by decide) i).trans (r _ m).1,
      (fr.eq sq 17 (by decide) i).trans (r _ m).2.1,
      (fr.eq sq 16 (by decide) i).trans (r _ m).2.2⟩
  · intro i m p
    rw [fr.gr 13 (sq.down (by decide)) (dir i) (room.down (s.room _ m)) (by decide) (.inl (by decide)),s.first _ m p]
  intro i m
  rw [fr.gr 13 (sq.down (by decide)) (dir (Reopen.tip x.book i)) (room.down (s.room _ (tipLive r m)))
      (by decide) (.inl (by decide)),s.last _ m]

theorem pricesAfter (price:Virtual.StateOf H V M m t₀ w K L₀ R₀ h)
    (stay:Protected H.main Y.main) (aux:Y.aux=H.aux) (paid:On Y t₀ w m):
    Virtual.StateOf Y V M m t₀ w K L₀ R₀ h:=by
  have gr (a:Bank) (ne:a≠Bank.gram) (i j k:Nat):WordRAM.get Y.main a i j k=WordRAM.get H.main a i j k:=by
    unfold WordRAM.get;rw [stay.other a ne]
  refine ⟨⟨paid.first,paid.next,by rw [aux];exact price.store.aux,?_,price.store.norm,price.store.size⟩,
    ⟨price.tags.slots,?_,?_,?_⟩,by rw [aux];exact price.aux⟩
  · intro i hi;rw [gr _ (by decide)];exact price.store.main i hi
  · intro i lo hi;rw [gr _ (by decide)];exact price.tags.flags i lo hi
  · intro i lo hi;rw [gr _ (by decide)];exact price.tags.left i lo hi
  intro i lo hi;rw [gr _ (by decide)];exact price.tags.right i lo hi

theorem widenDir (d:Pane.Directory b n D N X r name) (inc:n≤limit) (cap:Small b limit):
    Pane.Directory b limit D N X r name:=by
  refine ⟨d.lo,d.hi.trans inc,cap,?_,d.absent,d.ptr,d.list⟩
  intro i m
  have x:=d.hdr i m
  exact ⟨x.base,x.endAt.trans inc,x.cap,x.block,x.row,x.label,x.limit.trans inc⟩


theorem atlasAfter {Z:Tape F}
    (old:Atlas (Ordinary.lower b C (pack B X pc)) D N g)
    (first:Start prog u₀ (pack B X pc) n)
    (last:Start prog u₀ (pack B Z p) limit) (small:Small b n) (cap:Small b limit)
    (saved:Across N D X Z):
    Atlas (Ordinary.lower b C (pack B Z p)) D N g:=by
  apply old.keep
  intro i lo hi
  have a:=WordAudit.Clock.Agenda.Shelf.small _ old.okay
  have r:=old.small
  unfold WordAudit.Clock.Agenda.Shelf.links at hi
  unfold WordAudit.Clock.Agenda.Shelf.cells at lo hi
  have s:=old.room.down (show i≤D+48*N by omega)
  rw [FieldCPU.Trie.indexAt s (cap.down (last.moves.2 i)),FieldCPU.Trie.indexAt s (small.down (first.moves.2 i))]
  exact saved.bound _ (by omega) (by omega)
#print axioms routed
#print axioms pricesAfter
#print axioms atlasAfter
end WordAudit.Clock.Bind
-- WordAuditBindUnlocked.lean
namespace WordAudit.Sweep.Seed
open Lean.Grind ParityCode ParityMachine ParityRectRun
open WordRAM WordRAM.Native WordRAM.Native.Low32 WordRAM.Ordinary
open RollCode (Tape pack setI)
open WordRAM.FieldCPU (state Start env)
open StencilRelink (Buffer Frame)
open StencilPort (header)
open StencilCode (Atom Runs straight after act iterate)
set_option maxHeartbeats 1400000
set_option maxRecDepth 7300
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f N D B n pc r i j k:Nat} {X Y:Tape F} {ctrl:Ctrl F P} {H J:File b}
  {C:Codec F f} {I:InputROM b f} {prog:List Native.Code}
  {tab:TensorBlocks.Table} {S:FiveStore.Store F} {w:Nat} {u:Input F P} {sc:Scalars P}

open WordRAM.FieldCPU.Arena (pinned preserve)
open WordRAM.FieldCPU.Trie (Full spare outside)
variable {stop:Nat} {weights:Ix b→Word b}

open ForestLine.Executable PortChart.Exit
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {x:RoundState.Rotor.Sheet F P} {top:Nat} {name:Nat→Nat}

open WordAudit.Foreign.Weave
open WordRAM.FieldCPU.Gauss (arena high)
open PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Chronicle
open PortLedger (Record)
open PortChart (Job)
variable {buf:Nat→Nat→Int} {job:Job F P} {d:Record} {z:Sheet F P}
  {T:FiveStore.Store F} {Z:Tape F}


open WordRAM.Native.Low32.Chrono (tracks)
open WordRAM.Native.Low32.Chrono.Tint (number)
local notation "nd" => PortChart.Job.N job
local notation "ptr₀" => arena tab job


open WordRAM.FieldCPU.DonorScan.Deck (Site)
open WordAudit.Sweep.Pocket
variable {w₀ r₀ a₀:Nat}

theorem unlocked (C:Codec F f) (weights:Ix b→Word b)
    (loc:Section b tab pc stop prog) (atEnd:stop+3≤n)
    (place:span tab (nextPc tab (pc+3)+3+24)≤n) (first:pc+3≤n)
    (boot:Start prog job.u (pack ctrl X pc) n) (sp:Small b (n+work nd+x.line.width*StencilShearOne.fee tab w))
    (hdr:job.header=StencilPort.header tab) (hi:high job≤X.ix (StencilPort.header tab+1))
    (buffer:Buffer tab S nd w ptr₀ X)
    (dir:Pane.Directory b n ptr₀ nd X x.line name)
    (lim:∀i∈x.line.desk.shelf.axes,i<nd)
    (fit:top≤nd) (width:nd≤64*w*w)
    (m:Meta H.main nd x name) (model:WordField.Model x.line name top S)
    (r:Ready sc job.u x) (idle:x.line.next=none) (off:x.line.desk.meet=none)
    (co:Const H.env) (on₀:On H r₀ w₀ a₀):
    ∃Y T J k,Run C (env C job.u weights) prog (state C H (pack ctrl X pc))
      (.step (state C J (pack ctrl Y (stop+3)))) k ∧ k≤total tab w nd+420 ∧
      Start prog job.u (pack ctrl Y (stop+3)) (n+work nd+x.line.width*StencilShearOne.fee tab w) ∧
      Buffer tab T nd w ptr₀ Y ∧ high job≤Y.ix (StencilPort.header tab+1) ∧
      Pane.Directory b n ptr₀ nd Y x.line name ∧
      Meta J.main nd x name ∧ WordField.Model x.pre.line name top T ∧
      Across nd ptr₀ X Y ∧ Protected H.main J.main ∧ J.aux=H.aux ∧
      On J r₀ w₀ a₀ ∧ Const J.env ∧ x.line.width≤nd:=by
  have h:=gap job hdr
  have ⟨a1,a2,a3⟩:=scale_ok job
  have cap:X.ix (StencilPort.header tab+1)≤n:=boot.moves.2 _
  obtain ⟨⟨i,opening,fee₁⟩,fr,key⟩:=Pocket.run (ctrl:=ctrl) (X:=X) C (env C job.u weights)
    loc.before co on₀
  let A:=Forest.modify H (deposit H.main r₀ w₀ a₀)
  have mid:Meta A.main nd x name:=(Protected.enter fr).stay co.space r m lim
  have next:=stepPC (ret:=pc+3) (j:=0) boot (by omega)
  obtain ⟨Y,T,J,k,xs,path,amt,rig,count,⟨Z,h₀,h₁,h₂⟩,patch,aux,topo,perm,len⟩:=
    direct (H:=A) C weights loc.go (by omega) place next sp buffer (by omega) width fit
      (mid.install lim) mid.surface.ledger.active model r idle off
  have saved:=patch.gr 29 (co.space.down (by decide)) 0 small_zero (.inl (by decide))
  have slot:Stored J.main r₀ w₀ a₀:=
    ⟨(saved _).trans key.first,(saved _).trans key.next,(saved _).trans key.last⟩
  obtain ⟨⟨l,closing,fee₂⟩,on₁,co₁⟩:=words (ctrl:=ctrl) (X:=Y) C (env C job.u weights)
    loc.afterward rig.cue.toConst slot
  have hv:=StencilQuiet.low tab
  have low:=StencilShearOne.big buffer
  have same:Across nd ptr₀ X Y:=by
    refine ⟨?_,?_⟩
    · intro i m p
      exact (h₂.eq _ (by omega)).trans (h₀.keep _ (by omega) (by omega) p)
    intro i q
    exact (h₂.eq _ (by omega)).trans (h₀.keep _ (by omega) (by omega) (by omega))
  have fresh:high job≤Y.ix (StencilPort.header tab+1):=by
    have free:=buffer.live.free
    have apart:=buffer.live.apart
    have ptr:=buffer.ptr
    refine Nat.le_trans ?_ h₁.base
    rw [h₀.keep _ (by omega) (by omega) (by omega)]
    exact hi
  have dir₁:=Forest.directory (Y:=Y) dir (fun i lo up=>same.bound i (by omega) (by omega))
    lim len fit model.toIndexed
  exact ⟨Y,T,recovered J r₀ w₀ a₀,_,opening.append (path.append closing),by omega,
    stepPC (ret:=stop+3) (j:=0) (n:=n+work nd+x.line.width*StencilShearOne.fee tab w) rig.start (Nat.le_trans atEnd (by omega)),rig.buf,fresh,dir₁,mid.stay lim co.space r patch,rig.model,same,
    (Protected.enter fr).step patch,aux,on₁,co₁,len⟩

#print axioms unlocked
end WordAudit.Sweep.Seed
-- WordAuditBindPrior.lean
namespace WordAudit.Clock.Bind
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6500
variable {b f pc n D N i j k:Nat} {s t u:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}


open WordRAM.Native.Low32
open WordBootAuxCPU (atPC)
open Lean.Grind ForestLine.Executable ParityCode
variable {h:Nat} {P:Type} [IntModule P] [LE P] [DecidableLE P] {r:Frontline F P}
  {U:File b} {δ α β:State b f} {name:Nat→Nat} 


open Agenda (shift)
open WordRAM.Native.Low32.Deck (Given Result Colors)
open Pane (address)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]



variable {m:Nat}

open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open WordClockMin (task)
open Agenda Agenda.Shelf
open RollCode (Tape)
open PortChart.Exit PortChart.Exit.RoundState.Rotor
variable {X:Tape F} {x:Sheet F P} {g:Nat}


open Agenda.Carousel
open WordRAM.FieldCPU
open WordRAM.Native.Alarm (ReadyClock)
open PortController (grand)
open ParityPrice
open Native.Virtual.Feed (Quoted rows)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter (Large.receipt)
open Native.Virtual (vector prices)
variable {V:Store} {M:Nat→Int} {K l t₀ w h₀:Nat} {L₀ R₀:Nat→Nat}
  {u₀:Input F P} {sc:Scalars P} {A:Virtual.Feed.Map} {mapping:Coord→Option Nat} {H₀:File b}
local notation "s₀" => Agenda.shift D N

open WordRAM.FieldCPU.Repair.Reseat (At)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter
variable {Y:File b} {limit:Nat}
local notation "num₀" => WordRAM.Native.Virtual.Feed.rows s₀ N
local notation "vv" => vector V L₀ R₀
local notation "mm" => prices M L₀ R₀


open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Grid)

open StencilPort (header)

variable {tab:TensorBlocks.Table}



open PortBill (physical)


open RollCode (pack)
open StencilStartup (directory)
open WordRAM.FieldCPU.Repair.Reseat (Dock seedHeap)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full (startAt)

open StencilRelink (Buffer)
open WordAudit.Clock.Cap (Engine)
variable {a:RollKernel.Recipe .rect (2*k) (4*k+1)}
 {B:Ctrl F P} {top p:Nat} {S:FiveStore.Store F}

open WordRelative WordOrbit
open WordRAM.FieldCPU.Repair.Reseat
open WordBootWiredImage (clockStart Tail)
open FieldCPU.Gauss (high arena)
variable {J:PortChart.Job F P} {weights:Ix b→Word b}
    {y:Sheet F P} {L G:PortLedger.Record} {bill:Bill} {ac:Ready sc J.u x}
    {send₀ end₀:Nat→Nat} {ex:Joined.Exits} {resume halt alt terminal done:Nat}
    {tail₀:Tail} {init extra back front:List Code}

local notation "sz₃" => physical (Input.n (PortChart.Job.u J))
local notation "D₃" => arena (RollKernel.Recipe.tab a) J
local notation "sh₃" => Agenda.shift D₃ sz₃
local notation "num₃" => WordRAM.Native.Virtual.Feed.rows sh₃ sz₃
local notation "head₃" => header (RollKernel.Recipe.tab a)


open WordAudit.Sweep WordAudit.Sweep.Pocket WordAudit.Sweep.Seed
variable {before after:Nat}
local notation "wg" => FiveBound.width (Input.n (PortChart.Job.u J))
local notation "debit" => n+Seed.work sz₃+x.line.width*StencilShearOne.fee (RollKernel.Recipe.tab a) wg

theorem sweepInto
    (C:Codec F f) (weights:Ix b→Word b)
    (loc:Seed.Section b a.tab before after prog) (atEnd:after+3≤n)
    (place:WordAudit.Sweep.span a.tab (Seed.nextPc a.tab (before+3)+3+24)≤n) (first:before+3≤n)
    (boot:Start prog J.u (pack B X before) n) (sp:Small b (debit))
    (hdr:J.header=head₃) (hi:high J≤X.ix (head₃+1))
    (buf:Buffer a.tab S sz₃ wg D₃ X) (width:sz₃≤64*wg*wg)
    (dir:Pane.Directory b n D₃ sz₃ X x.line A.name)
    (num:X.ix 1=sz₃)
    (scale:Seal.kept D₃ sz₃ J.u X)
    (model:WordField.Model x.line A.name top S) (fit:top≤sz₃)
    (en:Enabled a.tab sc J.u x) (step:Debit ac L y G bill)
    (ticks:bill.ticks=1)
    (co:Const H.env)
    (price₀:Virtual.StateOf H V M m t₀ w K L₀ R₀ (num₃)) (hit:atReg H.env .hit m)
    (s:Supply H.main J.N x send₀ end₀)
    (surface:Surface H.main J.N x A.name)
    (live:Chrono.Relay.Live H.main J.N x.line.desk.s)
    (mark:Chrono.Tint.Marker.Stored H.main x.line)
    (al:Atlas (Ordinary.lower b C (pack B X before)) D₃ J.N (grand J.u)):
    ∃XX TT YY j,Run C (FieldCPU.env C J.u weights) prog (FieldCPU.state C H (pack B X before))
      (.step (FieldCPU.state C YY (pack B XX (after+3)))) j ∧ j≤Seed.total a.tab wg sz₃+420 ∧
      Start prog J.u (pack B XX (after+3)) (debit) ∧
      XX.ix head₃=sz₃ ∧ high J≤XX.ix (head₃+1) ∧
      Supply YY.main J.N x send₀ end₀ ∧
      Virtual.StateOf YY V M m t₀ w K L₀ R₀ (num₃) ∧ atReg YY.env .hit m ∧
      Surface YY.main J.N x A.name ∧ Pane.Directory b (debit) D₃ sz₃ XX x.line A.name ∧
      Atlas (Ordinary.lower b C (pack B XX (after+3))) D₃ J.N (grand J.u) ∧
      XX.ix (head₃+5)+sz₃=D₃ ∧ XX.ix 1=sz₃ ∧ Seal.kept D₃ sz₃ J.u XX ∧
      WordField.Model x.pre.line A.name top TT ∧
      Buffer a.tab TT sz₃ wg D₃ XX ∧
      Seed.Across sz₃ D₃ X XX ∧ Pocket.Protected H.main YY.main ∧ YY.aux=H.aux:=by
  obtain ⟨idle,off,_,_⟩:=cleared en step ticks
  have metadata:Meta H.main J.N x A.name:=by
    refine ⟨surface,live,mark,?_,s.blocks⟩
    obtain ⟨f,h,q⟩:=s.view
    intro i a
    have e:=(h i (s.room i a)).1
    rw [q _ a] at e
    exact e
  obtain ⟨XX,TT,YY,j,path,cost,start,buffer,endAt,d,v,m₀,kept,protect,aux,on,_,_⟩:=
    unlocked (job:=J) C weights loc atEnd place first boot sp hdr hi buf dir s.room fit width metadata
      model ac idle off co ⟨price₀.store.br,price₀.store.bw,hit⟩
  have inc:n≤debit:=by omega
  have large:Small b J.N:=al.room.down (by omega)
  have paid:=pricesAfter price₀ protect aux on
  refine ⟨XX,TT,YY,j,path,cost,start,buffer.live.dim,endAt,routed s ac protect v co.space large,
    paid,on.last,v.surface,widenDir d inc sp,atlasAfter al boot start (sp.down inc) sp kept,
    buffer.ptr.symm,(kept.fixed 1 (by decide)).trans num,?_,m₀,buffer,kept,protect,aux⟩
  exact ⟨(kept.bound (D₃+63*J.N) (by omega) (by omega)).trans scale.1,
      (kept.bound (D₃+63*J.N+1) (by omega) (by omega)).trans scale.2⟩
#print axioms sweepInto
end WordAudit.Clock.Bind
-- WordAuditBindStored.lean
namespace WordAudit.Clock.Bind
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6500
variable {b f pc n D N i j k:Nat} {s t u:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}


open WordRAM.Native.Low32
open WordBootAuxCPU (atPC)
open Lean.Grind ForestLine.Executable ParityCode
variable {h:Nat} {P:Type} [IntModule P] [LE P] [DecidableLE P] {r:Frontline F P}
  {U:File b} {δ α β:State b f} {name:Nat→Nat} 


open Agenda (shift)
open WordRAM.Native.Low32.Deck (Given Result Colors)
open Pane (address)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]



variable {m:Nat}

open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open WordClockMin (task)
open Agenda Agenda.Shelf
open RollCode (Tape)
open PortChart.Exit PortChart.Exit.RoundState.Rotor
variable {X:Tape F} {x:Sheet F P} {g:Nat}


open Agenda.Carousel
open WordRAM.FieldCPU
open WordRAM.Native.Alarm (ReadyClock)
open PortController (grand)
open ParityPrice
open Native.Virtual.Feed (Quoted rows)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter (Large.receipt)
open Native.Virtual (vector prices)
variable {V:Store} {M:Nat→Int} {K l t₀ w h₀:Nat} {L₀ R₀:Nat→Nat}
  {u₀:Input F P} {sc:Scalars P} {A:Virtual.Feed.Map} {mapping:Coord→Option Nat} {H₀:File b}
local notation "s₀" => Agenda.shift D N

open WordRAM.FieldCPU.Repair.Reseat (At)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter
variable {Y:File b} {limit:Nat}
local notation "num₀" => WordRAM.Native.Virtual.Feed.rows s₀ N
local notation "vv" => vector V L₀ R₀
local notation "mm" => prices M L₀ R₀


open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Grid)

open StencilPort (header)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (imageAt backPc)
variable {tab:TensorBlocks.Table}


open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Continued wiredKey)
open PortBill (physical)


open RollCode (pack)
open StencilStartup (directory)
open WordRAM.FieldCPU.Repair.Reseat (Dock seedHeap)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full (startAt)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (berth)
open StencilRelink (Buffer)
open WordAudit.Clock.Cap (Engine)
variable {a:RollKernel.Recipe .rect (2*k) (4*k+1)}
 {B:Ctrl F P} {top p:Nat} {S:FiveStore.Store F}
local notation "sz₁" => physical (Input.n u₀)
local notation "D₁" => directory (RollKernel.Recipe.tab a) (Input.n u₀)
local notation "sh₁" => Agenda.shift D₁ sz₁
local notation "num₁" => WordRAM.Native.Virtual.Feed.rows sh₁ sz₁
local notation "head₁" => header (RollKernel.Recipe.tab a)
local notation "goal₁" => outputPc (RollKernel.Recipe.tab a) (startBody (RollKernel.Recipe.tab a) pc)
local notation "rate₁" => due x t₀ w (grand u₀) sz₁


open WordRAM.FieldCPU.Repair.Reseat (storeAt ClockLow)
theorem stored
    (L:Placement b a.tab (startBody a.tab pc) prog)
    (take:Lines b (pc+2) (emit (Transient.take head₁) (pc+2)) prog) (pos:δ.pc.val=pc+2)
    (held:Large.Held a.tab sz₁ X δ B C)
    (ptr:X.ix (head₁+5)+sz₁=D₁) (num:X.ix 1=sz₁) (sz:X.ix head₁=sz₁)
    (even:u₀.m%2=0) (scale:Seal.kept D₁ sz₁ u₀ X)
    (pinned:∀i,41≤i→i≤50→index δ i=X.ix i)
    (ready:ReadyClock sc u₀ x)
    (legal:u₀.Legal) (cuts:x.book.cs.length≤2*grand u₀)
    (hdr:OnHeader δ X D₁ sz₁) (d:Pane.Directory b limit D₁ sz₁ X x.line A.name)
    (g₀:Given δ H D₁ sz₁ x.line A.name) (co:Const H.env)
    (atlas:Atlas δ D₁ sz₁ (grand u₀))
    (old:Large.receipt sc u₀ x δ mapping (num₁) (vv) (mm))
    (book:Quoted sc u₀ x A H₀ mapping m t₀ w K sh₁ sz₁ V M L₀ R₀)
    (state:Virtual.StateOf H V M m t₀ w K L₀ R₀ (num₁))
    (hit:atReg H.env .hit m)
    (mass:Small b (Repair.Reseat.reserve a u₀ (seedHeap x) (n+Transient.cost sz₁+rate₁+8)))
    (bound:∀i∈(task x).xs,i<sz₁)
    (inc:limit≤n)
    (model:WordField.Model x.line A.name top S) (fit:top≤sz₁)
    (size:goal₁+9+125≤n)
    (high:D₁+105*sz₁≤X.ix (head₁+1))
    (start:Start prog u₀ (pack B X p) limit)
    (buf:Buffer a.tab S sz₁ (FiveBound.width u₀.n) D₁ X)
    (orig:Arena.Shown C B a.tab sz₁ D₁ X δ n):
    ∃υ Y j,Run C I prog ⟨δ,H⟩ (.step ⟨υ,Y⟩) j ∧ j≤Transient.cost sz₁+rate₁ ∧
      Dock a C u₀ prog S B X sc x mapping num₁ t₀ w K (vv) (mm) A.name top
        (startAt D₁ sz₁) (Repair.Reseat.SeedStage.spanLen x) D₁ goal₁ (goal₁+9) (n+j) υ Y ∧
      Large.receipt sc u₀ x υ mapping (num₁) (vv) (mm) ∧
      Virtual.StateOf Y V M m t₀ w K L₀ R₀ (num₁) ∧ atReg Y.env .hit m ∧
      Transient.Vault υ D₁ sz₁ (grand u₀) ∧
      OnHeader υ X D₁ sz₁ ∧
      (∀i,41≤i→i≤50→index υ i=X.ix i) ∧
      (∀i,D₁+63*sz₁≤i→i<D₁+63*sz₁+2→index υ i=X.ix i) ∧
      ∃U,Deck.Still H U ∧ Scratch.Washed U Y:=by
  have lit:=Nat.le_trans start.prog inc
  have e:D₁=head₁+8+3*sz₁:=rfl
  have wide:40<head₁:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have space:Small b (D₁+105*sz₁):=mass.down (by
    have h:X.ix (head₁+1)≤limit:=start.moves.2 (head₁+1);unfold Repair.Reseat.reserve;omega)
  obtain ⟨σ,q,run₀,fee,atσ,bid,keep,show₀,head,al,g,vault,frame⟩:=
    storeAt (C:=C) (I:=I) take pos wide e high ptr num lit
      (mass.down (by unfold Repair.Reseat.reserve;omega)) space old held orig hdr atlas g₀
  have ar:=Archive.ofHeld keep (space.down (by omega)) al.okay al.small ptr num sz even scale
  obtain ⟨υ,Y,j,run,cost,dock,stamp',reg,amount,past,out,save,stamp,saved⟩:=
    certified (C:=C) (I:=I) L atσ ready legal cuts head d g co al ar (space.down (by omega))
      bid book state hit (ClockLow show₀).1 (mass.down (by unfold Repair.Reseat.reserve;omega))
      bound (Nat.le_trans inc (Nat.le_add_right _ q)) model fit (by omega) (by omega) start buf show₀
  have pos₀:0<sz₁:=by have:=al.okay;have:=al.small;omega
  refine ⟨υ,Y,_,run₀.append run,Nat.add_le_add fee cost,?_,stamp',reg,amount,?_,out,?_,?_,saved⟩
  · simpa only [Nat.add_assoc] using dock
  · exact vault.keep (fun i lo hi=>past i (space.down (by omega)) lo)
  · intro i l r
    rw [save i l r,frame.kept _ (space.down (by omega)) (by unfold Transient.safe;omega)
      (by unfold Transient.vault;omega)]
    exact pinned _ l r
  intro i l r
  rw [stamp i l r]
  exact keep.keep _ (space.down (by omega)) (by unfold WordRAM.FieldCPU.Trie.rootAt;omega)
#print axioms stored
end WordAudit.Clock.Bind
-- WordAuditBindOpen.lean
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)






namespace Roster.Journal
open Ingest (Config Incoming Same bit)
open PortEpoch.Physical.Sparse (reals hitCuts)
open WordOrbit.Packed (flip)
open Source (contactAt)
open ParityConnectGate (turn swapGate popLength)
open ParityBud (ends pop)
open ParityPeelPass (Gate)
open ParityBare (stay)
variable {H : Harvest F P} {B : List Nat} {routes : Nat→List Nat}

open ParityLayout (dr dc)
open WordOrbit.Packed (Dense renew)

variable {c : Cursor sc u}

open Codegen (Billable)
open Flat (atAxis)
variable {d p q l : Nat} {e a₀ a₁ : Expr} {xs ys : List Nat} {f : Nat→Nat} 



open Carry.Switch.Residual (Dues)
variable {N : Nat}



variable {g z' : Mem b} {e₀ e₁ : Expr} {k' : Nat}

open WordOrbit.Stamp (Patch Birth rest charge)
variable {W : Books P} {loss : Option Nat} {gate : Option (Birth F P)}

open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open WordBootAuxCPU (atPC)
variable {f₀ : Nat} {C : Codec F f₀} {I : InputROM b f₀} {σ : Ordinary.State b f₀}
    {file : File b} {prog : List Code} {pc : Nat}
open PortBill (physical)
open WordRelative.Source (Reach)
open Chrono Chrono.Tint ParityUnits
variable {tick : WordAudit.Tick F P} {rel : Bool}
namespace Meter
open WordClockMin (falling)
open Ingest (dir)
open Alarm (capLegs)
open WordAudit.Clock.Cap (queue)
variable {e₂ : Expr}
open Flat.Trie
open Probe (index Lines)
open WordAudit.Clock.Cap (Mirrored View)
variable {A D₀:Nat→Nat} {base root:Nat} {τ:Ordinary.State b f₀}

open Alarm (Ground Label)
open WordClockMin (role hgt)
variable {V:Store} {M:Nat→Int} {dec:Coord→Option Nat}


namespace Large
open FieldCPU.Trie (Open project rootAt startAt Board)
open FieldCPU (link Start state)
open FieldCPU.Gauss (high arena)
open StencilPort (header)
open RollCode (pack)
variable {J:PortChart.Job F P} {X:RollCode.Tape F} {orig:ParityCode.Ctrl F P}
    {front back:List Code} {weights:Ix b→Word b}


open WordAudit.Clock.Cap (Engine)
variable {w₀ K alt:Nat} {U:File b}

open Alarm (ReadyClock)

open FiveIndexCost (depth)



open Probe (set set_ok set_index setpc)





open FieldCPU.Trie (indexAt)




open FieldCPU.Repair.Reseat (Dock Between Localized Span reserve seedHeap)
open WordAudit.Clock.Heap.Seed (Wired firstNode)
open WordClockMin (pair)
open StencilRelink (Buffer)
open FiveBound (width)

variable {recipe:RollKernel.Recipe .rect (2*k) (4*k+1)} {S:FiveStore.Store F}
   {top len z:Nat} {names:Nat→Nat} {lhs rhs:Nat→Nat} {rows:Nat} {V₀:Store} {M₀:Nat→Int}

open WordAudit.Foreign.Weave (OnHeader Surface)
open WordAudit.Clock.Agenda.Shelf (Atlas)
open Probe (Lines)
local notation "yard₀" => arena (RollKernel.Recipe.tab recipe) J
def CapShared (H Z:File b):Prop:=
  ∃(g:Mem b) (U:File b),Chrono.Frame H.main g 8 18 ∧ Same g U.main 5 4 1 ∧
    U.aux=H.aux ∧ ∀lane a i j k,¬Scratch.Reserved a i j k→Z.bank lane a i j k=U.bank lane a i j k

theorem CapShared.after {H Z Q R:File b} (shared:CapShared H Z)
    (still:Deck.Still Z Q) (washed:Scratch.Washed Q R):CapShared H R:=by
  obtain ⟨g,U,h,v,e,f⟩:=shared
  refine ⟨g,U,h,v,e,?_⟩
  intro lane a i j k off
  refine (washed.clean.bank lane a i j k off).trans (Eq.trans ?_ (f lane a i j k off))
  simp only [File.bank,still.aux,still.main]

theorem openSafe (C:Codec F f₀) (file:File b) (weights:Ix b→Word b)
    (front back:List Code)
    (pre:Start (program recipe.tab front back) J.u (pack orig X front.length) n)
    (hdr:J.header=header recipe.tab) (dim:X.ix (header recipe.tab)=J.N)
    (endAt:high J≤X.ix (header recipe.tab+1)) (budget:Small b (n+(1428*J.N+348)))
    (wide:Small b (start recipe.tab front+33))
    (s:Supply file.main J.N x A D₀)
    {a:Ready sc J.u x} (en:Enabled recipe.tab sc J.u x) (step:Debit a D y E bill)
    (ticks:bill.ticks=1) (track:Tracked J.u x D)
    (act:Accounts sc J.u x V M dec m A D₀) (fit:m≤64*J.N)
    (engine:Engine sc J.u file dec K m r w₀ V M)
    (price:Virtual.StateOf file V₀ M₀ rows r w₀ K lhs rhs m)
    (hit:atReg file.env .hit rows)

    (surf:Surface file.main J.N x names)
    (dir:Pane.Directory b n (yard₀) J.N X x.line names)
    (lim:∀i∈axes x,names i<J.N)
    (intro:Lines b (start recipe.tab front+33) WordAudit.Clock.Bind.flags (program recipe.tab front back))
    (view:Atlas (lower b C (pack orig X front.length)) (yard₀) J.N (grand J.u)):
    ∃δ Z q,Run C ⟨Ordinary.image b C J.u,weights⟩ (program recipe.tab front back)
        (state C file (pack orig X front.length)) (.step ⟨δ,Z⟩) q ∧ q≤costBound J.u r w₀+2 ∧
      δ.pc.val=start recipe.tab front+33+2 ∧ receipt sc J.u x.pre δ dec m V M ∧
      Held recipe.tab J.N X δ orig C ∧
      FieldCPU.Arena.Shown C orig recipe.tab J.N (yard₀) X δ (n+q) ∧
      OnHeader δ X (yard₀) J.N ∧ Atlas δ (yard₀) J.N (grand J.u) ∧
      Deck.Given δ Z (yard₀) J.N x.pre.line names ∧ Const Z.env ∧
      Virtual.StateOf Z V₀ M₀ rows r w₀ K lhs rhs m ∧ atReg Z.env .hit rows ∧
      ReadyClock sc J.u x.pre ∧ Pane.Directory b n (yard₀) J.N X x.pre.line names ∧
      Supply Z.main J.N x A D₀ ∧ CapShared file Z ∧
      (∀i,41≤i→i≤50→index δ i=X.ix i):=by
  obtain ⟨τ,U,q,e,l,pos,res,kept,vis,_,ei,tw,eng,src,bk,eq,pin⟩:=
    proceedKeep (J:=J) (T:=recipe.tab) (X:=X) (orig:=orig) C file weights front back pre hdr dim
      endAt budget wide s en step ticks track act fit engine
  have fee:q≤costBound J.u r w₀:=l
  have both:=bk.keep price hit (budget.down (by omega))
  have frame:Between (lower b C (pack orig X front.length)) τ
      (header recipe.tab) (rootAt (header recipe.tab) J.N):=by
    intro i lo hi sm
    rw [kept.keep _ sm (.inr (.inr (.inl ⟨lo,hi⟩))),FieldCPU.Trie.indexAt sm
      (budget.down (Nat.le_trans (pre.moves.2 i) (by omega)))]

  have num:0<J.N:=by have:=view.small;have:=view.okay;omega
  have spacing:header recipe.tab≤(yard₀):=by
    change header recipe.tab≤header recipe.tab+8+3*J.N;omega
  have bound:rootAt (header recipe.tab) J.N=(yard₀)+96*J.N:=by
    change header recipe.tab+8+99*J.N=header recipe.tab+8+3*J.N+96*J.N;omega
  have space:Small b ((yard₀)+60*J.N):=budget.down (by have:=dir.hi;omega)
  have on:OnHeader τ X (yard₀) J.N:=by
    intro i a z
    exact kept.keep i (space.down (by omega)) (by omega)
  have plan:Atlas τ (yard₀) J.N (grand J.u):=by
    apply view.keep
    intro i lo hi
    have s₁:=WordAudit.Clock.Agenda.Shelf.small _ view.okay
    have s₂:=view.small
    unfold WordAudit.Clock.Agenda.Shelf.links at hi
    unfold WordAudit.Clock.Agenda.Shelf.cells at lo hi
    exact frame _ (by omega) (by omega) (space.down (by omega))
  have small:Small b 66:=budget.down (by omega)
  obtain ⟨σ₀,σ₁,original⟩:=eq
  obtain ⟨_,_,trail,clock⟩:=WordAudit.Clock.Bind.cleared en step ticks
  have d:=WordAudit.Clock.Bind.sweptDir dir trail
  have paint:=WordAudit.Clock.Bind.colors surf s original trail small
  have now:=WordAudit.Clock.Bind.givenAt d space on (fun i v=>lim i (by rw [trail.structural.2.2.2.1] at v;exact v)) paint
  obtain ⟨r₃,co,place⟩:=WordAudit.Clock.Bind.resetFlags (H:=U) (C:=C) (I:=⟨Ordinary.image b C J.u,weights⟩) intro pos small
  refine ⟨go τ _,WordAudit.Clock.Bind.litFile U,_,e.append r₃,Nat.add_le_add_right fee _,place,?_,?_,?_,on,?_,?_,co,
    WordAudit.Clock.Bind.litState both.1,both.2,clock,d,src,?_,?_⟩
  · exact res.keep (small.down (by decide)) (fun _ _ _ _=>rfl)
  · exact ⟨kept.keep,kept.data,kept.out⟩
  · exact ⟨vis.keep,vis.data,vis.out,fun i l=>Nat.le_trans (vis.low i l) (by omega)⟩
  · exact plan.keep (fun _ _ _=>rfl)
  · exact ⟨now.low,now.extent,now.bound,now.ready,now.absent⟩
  · obtain ⟨g,J',h,v,a,e⟩:=original.shared
    refine ⟨g,J',h,v,a,?_⟩
    intro lane t i j k off
    have := e.bank lane t i j k off
    simpa only [File.bank,WordAudit.Clock.Bind.litFile,Flat.Freeze.setReg] using this
  intro i lo hi
  have sm:=small.down (show i≤66 by omega)
  by_cases off:i<header recipe.tab
  · exact pin i sm lo off
  exact kept.keep _ sm (by have:=view.small;have:=view.okay;omega)
#print axioms openSafe
end Large
end Meter
end Roster.Journal
end Salary
end WordRAM.Native.Low32
-- WordAuditBindEngaged.lean
namespace WordAudit.Clock.Bind
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6500
variable {b f pc n D N i j k:Nat} {s t u:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}


open WordRAM.Native.Low32
open WordBootAuxCPU (atPC)
open Lean.Grind ForestLine.Executable ParityCode
variable {h:Nat} {P:Type} [IntModule P] [LE P] [DecidableLE P] {r:Frontline F P}
  {U:File b} {δ α β:State b f} {name:Nat→Nat} 


open Agenda (shift)
open WordRAM.Native.Low32.Deck (Given Result Colors)
open Pane (address)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]



variable {m:Nat}

open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open WordClockMin (task)
open Agenda Agenda.Shelf
open RollCode (Tape)
open PortChart.Exit PortChart.Exit.RoundState.Rotor
variable {X:Tape F} {x:Sheet F P} {g:Nat}


open Agenda.Carousel
open WordRAM.FieldCPU
open WordRAM.Native.Alarm (ReadyClock)
open PortController (grand)
open ParityPrice
open Native.Virtual.Feed (Quoted rows)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter (Large.receipt)
open Native.Virtual (vector prices)
variable {V:Store} {M:Nat→Int} {K l t₀ w h₀:Nat} {L₀ R₀:Nat→Nat}
  {u₀:Input F P} {sc:Scalars P} {A:Virtual.Feed.Map} {mapping:Coord→Option Nat} {H₀:File b}
local notation "s₀" => Agenda.shift D N

open WordRAM.FieldCPU.Repair.Reseat (At)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter
variable {Y:File b} {limit:Nat}
local notation "num₀" => WordRAM.Native.Virtual.Feed.rows s₀ N
local notation "vv" => vector V L₀ R₀
local notation "mm" => prices M L₀ R₀


open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Grid)

open StencilPort (header)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (imageAt backPc)
variable {tab:TensorBlocks.Table}


open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Continued wiredKey)
open PortBill (physical)


open RollCode (pack)
open StencilStartup (directory)
open WordRAM.FieldCPU.Repair.Reseat (Dock seedHeap)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full (startAt)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (berth)
open StencilRelink (Buffer)
open WordAudit.Clock.Cap (Engine)
variable {a:RollKernel.Recipe .rect (2*k) (4*k+1)}
 {B:Ctrl F P} {top p:Nat} {S:FiveStore.Store F}

open WordRelative WordOrbit
open WordRAM.FieldCPU.Repair.Reseat
open WordBootWiredImage (clockStart Tail)
open FieldCPU.Gauss (high arena)
variable {J:PortChart.Job F P} {weights:Ix b→Word b}
    {y:Sheet F P} {L G:PortLedger.Record} {bill:Bill} {ac:Ready sc J.u x}
    {send₀ end₀:Nat→Nat} {ex:Joined.Exits} {resume halt alt terminal done:Nat}
    {tail₀:Tail} {init extra back front:List Code}

local notation "sz₃" => physical (Input.n (PortChart.Job.u J))
local notation "D₃" => arena (RollKernel.Recipe.tab a) J
local notation "sh₃" => Agenda.shift D₃ sz₃
local notation "num₃" => WordRAM.Native.Virtual.Feed.rows sh₃ sz₃
local notation "head₃" => header (RollKernel.Recipe.tab a)

theorem budgetExtra (v:Input F P) (x:Sheet F P) (r w:Nat):
    let n:=physical v.n
    Large.costBound v r w + 2 + Transient.cost n +
      due x r w (grand v) n + Transient.cost n + 24 ≤ Carousel.calendar v x r w:=by
  dsimp only
  unfold due gridBill enterCost closeBill WordAudit.Clock.Bind.price WordAudit.Clock.Bind.tariff Transient.cost Carousel.calendar
  dsimp only
  omega

theorem bounds
    (hdr:J.header=header a.tab) (endAt:high J≤X.ix (head₃+1))
    (en:Enabled a.tab sc J.u x) (track:Tracked J.u x L)
    (active:Ready sc J.u x)
    (mass:Small b (Repair.Reseat.reserve a J.u (seedHeap x.pre) (n+Carousel.calendar J.u x.pre t₀ w+8))):
    D₃+105*sz₃≤X.ix (head₃+1) ∧ x.pre.book.cs.length≤2*grand J.u ∧
      Small b (n+(1428*J.N+348)):=by
  have le:J.u.m≤J.u.n:=en.legal.2.1
  have big:=en.big
  have wide:105≤J.N:=by unfold PortChart.Job.N;omega
  refine ⟨Nat.le_trans ?_ endAt,?_,mass.down ?_⟩
  · have:=Nat.mul_le_mul_right J.N wide
    change header a.tab+8+3*J.N+105*J.N≤J.base+J.N*J.N
    unfold PortChart.Job.base
    omega
  · obtain ⟨_,p⟩:=track
    exact p.hist.place.bound p.hist.valid.final active.state.mounted.st.escrow.unique
  unfold Repair.Reseat.reserve Carousel.calendar
  dsimp only
  change n+(1428*physical J.u.n+348)≤_
  omega
#print axioms bounds

theorem engaged
    (prev:front=clockStart a ex resume halt init)
    (entry:pc=Large.start a.tab front+33)
    (place:terminal=pc+(mountedAt a.tab pc).length) (dst:done=returnPc a (terminal+9)+2)
    (program:prog=Campus.mounted a ex resume halt alt tail₀ init (mountedAt a.tab pc) extra back)
    (pre:Start prog J.u (pack B X front.length) n)
    (hdr:J.header=header a.tab) (dim:X.ix head₃=J.N)
    (endAt:high J≤X.ix (head₃+1)) (cap:Small b (n+(1428*J.N+348)))
    (s:Supply H.main J.N x send₀ end₀)
    (en:Enabled a.tab sc J.u x) (step:Debit ac L y G bill)
    (ticks:bill.ticks=1) (track:Tracked J.u x L)
    (act:Accounts sc J.u x (vv) (mm) mapping num₃ send₀ end₀)
    (book:Quoted sc J.u x A H₀ mapping m t₀ w K sh₃ sz₃ V M L₀ R₀)
    (price₀:Virtual.StateOf H V M m t₀ w K L₀ R₀ (num₃))
    (hit:atReg H.env .hit m)
    (surf:Surface H.main J.N x A.name)
    (dir:Pane.Directory b n D₃ J.N X x.line A.name)
    (lim:∀i∈WordOrbit.Address.axes x,A.name i<J.N)
    (view:Atlas (Ordinary.lower b C (pack B X front.length)) D₃ J.N (grand J.u))
    (ptr:X.ix (head₃+5)+sz₃=D₃) (num:X.ix 1=sz₃)
    (scale:Seal.kept D₃ sz₃ J.u X)
    (cuts:x.pre.book.cs.length≤2*grand J.u)
    (mass:Small b (Repair.Reseat.reserve a J.u (seedHeap x.pre) (n+Carousel.calendar J.u x.pre t₀ w+8)))
    (model:WordField.Model x.pre.line A.name top S) (fit:top≤sz₃)
    (hi:D₃+105*sz₃≤X.ix (head₃+1))
    (buf:Buffer a.tab S sz₃ (FiveBound.width J.u.n) D₃ X):
    ∃υ Y j,Run C (FieldCPU.env C J.u weights) prog (FieldCPU.state C H (pack B X front.length))
      (.step ⟨υ,Y⟩) j ∧ j+Transient.cost sz₃+24≤Carousel.calendar J.u x.pre t₀ w ∧
      Dock a C J.u prog S B X sc x.pre mapping num₃ t₀ w K (vv) (mm) A.name top
        (startAt D₃ sz₃) (Repair.Reseat.SeedStage.spanLen x.pre) D₃ terminal (terminal+9) (n+j) υ Y ∧
      Large.receipt sc J.u x.pre υ mapping (num₃) (vv) (mm) ∧
      Virtual.StateOf Y V M m t₀ w K L₀ R₀ (num₃) ∧ atReg Y.env .hit m ∧
      Transient.Vault υ D₃ sz₃ (grand J.u) ∧
      OnHeader υ X D₃ sz₃ ∧
      (∀i,41≤i→i≤50→index υ i=X.ix i) ∧
      (∀i,D₃+63*sz₃≤i→i<D₃+63*sz₃+2→index υ i=X.ix i) ∧
      Large.CapShared H Y ∧ Campus.Location a b terminal done alt prog extra ∧ done+16+35≤n ∧ alt≤n:=by
  obtain ⟨⟨post,e⟩,loc,small,location,space,altBound,size,wide⟩:=
    Campus.bridge front prev entry place dst program pre.prog (cap.down (by omega))
  obtain ⟨flags,save,body⟩:=mount loc small
  have raw:=book.equipped true true
  have engine:Engine sc J.u H mapping K num₃ t₀ w (vv) (mm):=
    ⟨price₀.table,raw.order,raw.covers,raw.size,raw.room⟩
  have room:num₃≤64*J.N:=by
    have d:3*sz₃≤D₃:=by unfold arena directory physical;omega
    have q:=(Agenda.separate D₃ sz₃ d).2.1
    have a₁:0<grand J.u:=view.okay
    have a₂:32*grand J.u≤sz₃:=view.small
    change sh₃+2*sz₃+1≤64*sz₃;omega
  have pre₀:=pre
  rw [entry] at flags
  rw [e] at pre₀ flags
  obtain ⟨δ,Z,q,r₀,c₀,pos,old,held,orig,on,al,g,co,state',hit',ready,d,_,shared,pin⟩:=
    Large.openSafe (recipe:=a) (J:=J) (X:=X) (orig:=B) C H weights front _ pre₀
      hdr dim endAt cap wide s en step ticks track act room engine price₀ hit surf dir lim flags view
  rw [←e] at r₀
  rw [←entry] at pos
  obtain ⟨_,_,trail,_⟩:=cleared en step ticks
  have bound:∀i∈(task x.pre).xs,i<sz₃:=by
    intro i h
    change i∈x.pre.line.desk.shelf.axes at h
    rw [trail.structural.2.2.2.1] at h
    exact s.room i h
  have fee:=budgetExtra J.u x.pre t₀ w
  dsimp only at fee
  have atEnd:terminal=outputPc a.tab (startBody a.tab pc):=place.trans (mountedEnd ..)
  rw [atEnd] at size
  obtain ⟨υ,Y,j,r₁,c₁,dock,stamp',reg,amount,vault,out,keep,scale',U,still,washed⟩:=
    stored (C:=C) (I:=FieldCPU.env C J.u weights) body save pos held ptr num dim en.even scale pin
      ready en.legal cuts on d g co al old (quoted trail book) state' hit'
      (mass.down (by unfold Repair.Reseat.reserve;omega)) bound (Nat.le_add_right _ _) model fit
      (by omega) hi pre buf orig
  refine ⟨υ,Y,_,r₀.append r₁,by omega,?_,stamp',reg,amount,vault,out,keep,scale',shared.after still washed,
    location,space,altBound⟩
  rw [atEnd]
  simpa only [Nat.add_assoc,arena] using dock
#print axioms engaged
end WordAudit.Clock.Bind
-- WordClockOnImage.lean
namespace WordAudit.Clock.Bind
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6500
variable {b f pc n D N i j k:Nat} {s t u:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}


open WordRAM.Native.Low32
open WordBootAuxCPU (atPC)
open Lean.Grind ForestLine.Executable ParityCode
variable {h:Nat} {P:Type} [IntModule P] [LE P] [DecidableLE P] {r:Frontline F P}
  {U:File b} {δ α β:State b f} {name:Nat→Nat} 


open Agenda (shift)
open WordRAM.Native.Low32.Deck (Given Result Colors)
open Pane (address)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]



variable {m:Nat}

open WordClockMin (task)
open Agenda Agenda.Shelf
open RollCode (Tape)
open PortChart.Exit PortChart.Exit.RoundState.Rotor
variable {X:Tape F} {x:Sheet F P} {g:Nat}


open Agenda.Carousel
open WordRAM.FieldCPU
open WordRAM.Native.Alarm (ReadyClock)
open PortController (grand)
open ParityPrice
open Native.Virtual.Feed (Quoted rows)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter (Large.receipt)
open Native.Virtual (vector prices)
variable {V:Store} {M:Nat→Int} {K l t₀ w h₀:Nat} {L₀ R₀:Nat→Nat}
  {u₀:Input F P} {sc:Scalars P} {A:Virtual.Feed.Map} {mapping:Coord→Option Nat} {H₀:File b}
local notation "s₀" => Agenda.shift D N

open WordRAM.FieldCPU.Repair.Reseat (At)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter
variable {Y:File b} {limit:Nat}
local notation "num₀" => WordRAM.Native.Virtual.Feed.rows s₀ N
local notation "vv" => vector V L₀ R₀
local notation "mm" => prices M L₀ R₀



open StencilPort (header)
variable {tab:TensorBlocks.Table}


open PortBill (physical)


open RollCode (pack)
open StencilStartup (directory)
open WordRAM.FieldCPU.Repair.Reseat (Dock seedHeap)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full (startAt)
open StencilRelink (Buffer)
open WordAudit.Clock.Cap (Engine)
variable {a:RollKernel.Recipe .rect (2*k) (4*k+1)}
 {B:Ctrl F P} {top p:Nat} {S:FiveStore.Store F}

open WordRelative WordOrbit
open WordRAM.FieldCPU.Repair.Reseat
open WordBootWiredImage (clockStart Tail)
open FieldCPU.Gauss (high arena)
variable {J:PortChart.Job F P} {weights:Ix b→Word b}
    {y:Sheet F P} {L G:PortLedger.Record} {bill:Bill} {ac:Ready sc J.u x}
    {send₀ end₀:Nat→Nat} {ex:Joined.Exits} {resume halt alt terminal done:Nat}
    {tail₀:Tail} {init extra back front:List Code}

local notation "sz₃" => physical (Input.n (PortChart.Job.u J))
local notation "D₃" => arena (RollKernel.Recipe.tab a) J
local notation "sh₃" => Agenda.shift D₃ sz₃
local notation "num₃" => WordRAM.Native.Virtual.Feed.rows sh₃ sz₃
local notation "head₃" => header (RollKernel.Recipe.tab a)


open Fine (schedule missFee)
open Native.Alarm (Ground)
open WordAudit (blockWidth blockCount)
open Repair.Reseat.SeedStage.Full (roomAt)

/-- A charged positive-tick path from the pre-cap image through a concrete
calendar construction, dispatch, origin installation and template recovery. -/
theorem calendarRun
    (prev:front=clockStart a ex resume halt init)
    (entry:pc=Large.start a.tab front+33)
    (place:terminal=pc+(mountedAt a.tab pc).length) (dst:done=returnPc a (terminal+9)+2)
    (program:prog=Campus.mounted a ex resume halt alt tail₀ init (mountedAt a.tab pc)
      (Origin.upgrade++(Campus.exit a done++extra)) back)
    (pre:Start prog J.u (pack B X front.length) n)
    (hdr:J.header=header a.tab) (dim:X.ix head₃=J.N)
    (endAt:high J≤X.ix (head₃+1))
    (s:Supply H.main J.N x send₀ end₀)
    (en:Enabled a.tab sc J.u x) (step:Debit ac L y G bill)
    (ticks:bill.ticks=1) (track:Tracked J.u x L)
    (act:Accounts sc J.u x (vv) (mm) mapping num₃ send₀ end₀)
    (book:Quoted sc J.u x A H₀ mapping m t₀ w K sh₃ sz₃ V M L₀ R₀)
    (price₀:Virtual.StateOf H V M m t₀ w K L₀ R₀ (num₃))
    (hit:atReg H.env .hit m)
    (surf:Surface H.main J.N x A.name)
    (dir:Pane.Directory b n D₃ J.N X x.line A.name)
    (lim:∀i∈WordOrbit.Address.axes x,A.name i<J.N)
    (view:Atlas (Ordinary.lower b C (pack B X front.length)) D₃ J.N (grand J.u))
    (ptr:X.ix (head₃+5)+sz₃=D₃) (num:X.ix 1=sz₃)
    (scale:Seal.kept D₃ sz₃ J.u X)
    (model:WordField.Model x.pre.line A.name top S) (fit:top≤sz₃)
    (buf:Buffer a.tab S sz₃ (FiveBound.width J.u.n) D₃ X)

    {W₀:Nat} (input:WordSize.Axis.Integers sc J.u W₀)
    (main:WordSize.maxPrice J.u W₀≤K) (advance:ac.step=some y)
    (space:Linear.RoomFor b 4 1 K w 1 1)
    (priceFit:m≤sh₃) (blk:w=blockWidth (grand J.u))
    (room:Small b (n+headroom a J.u t₀ w)):
    ∃h Z V' M' τ Y,Run C (FieldCPU.env C J.u weights) prog
        (FieldCPU.state C H (pack B X front.length)) (.step ⟨τ,Z⟩) h ∧
      TripleTable Z V' M' (m+1) t₀ w K ∧ Origin.ReadyAt Z (m+1) ∧ Const Z.env ∧
      (∀p i j,Small b p→Small b i→Small b j→notClock p i j→
        get Z.main .gram p i j=get H.main .gram p i j) ∧
      get Z.main .gram 13 0 1=m ∧
      Bias.Focused sc J.u y V' M' mapping (m+1) m ∧
      Stitch.Resident sc (Ground J.u) V' M' mapping (m+1) m (WordClockMin.o y) ∧
      (∀l<m,V' l=V l ∧ M' l=M l) ∧
      τ.pc.val=done+16+35+551 ∧
      Buffer a.tab S sz₃ (FiveBound.width J.u.n) D₃ Y ∧
      Start prog J.u (pack B Y τ.pc.val) (n+headroom a J.u t₀ w) ∧
      Ordinary.lower b C (pack B Y τ.pc.val)=τ ∧ Atlas τ D₃ sz₃ (grand J.u) ∧
      Selected sc x.pre τ (-WordClockMin.o y) ∧ x.pre.time sc=some (WordClockMin.o x.pre-WordClockMin.o y) ∧
      At (done+16+35+551) extra prog ∧ sameAxis X Y D₃ sz₃ ∧
      h+clockBank a J.u (missFee J.u t₀ w) y ≤
        clockBank a J.u (missFee J.u t₀ w) x+service a J.u t₀ w:=by
  have dimW:w≤4*grand J.u:=by
    rw [blk]
    have e:=WordAudit.blockDims (WordAudit.sizes en.legal).1
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ e.1) e.2.2.2
  have cost:=ticket_le en step ticks track n t₀ w dimW
  have mass:Small b (Repair.Reseat.reserve a J.u (seedHeap x.pre)
      (n+Carousel.calendar J.u x.pre t₀ w+8)):=(room.down cost).down (by unfold ticket;omega)
  obtain ⟨hi,cuts,cap⟩:=bounds hdr endAt en track ac mass
  have prep:=engaged (weights:=weights) prev entry place dst program pre hdr dim endAt cap s
    en step ticks track act book price₀ hit surf dir lim view ptr num scale cuts mass model fit hi buf
  obtain ⟨h,Z,V',M',τ,Y,run,table,ready,constants,data,origin,focus,res,old,here,buf',startAt,
    eq,atlas,sel,amount,after,keep,bill⟩:=calendarTail pre cap en step ticks track book view ptr cuts
      hi prep (unitFee x) input main advance space priceFit blk (room.down cost)
  exact ⟨h,Z,V',M',τ,Y,run,table,ready,constants,data,origin,focus,res,old,here,buf',
    increase startAt cost,eq,atlas,sel,amount,after,keep,billed bill⟩

#print axioms calendarRun
end WordAudit.Clock.Bind
-- WordAuditBindSection.lean
namespace WordAudit.Sweep.Seed
open WordRAM WordRAM.Native WordRAM.FieldCPU.Repair.Reseat
open StencilCode (size)
open StencilShearOne (cmd)
open WordBootWiredImage (clockStart computed_append)
set_option maxHeartbeats 2200000
set_option maxRecDepth 7200
variable {b k pc n stop:Nat} {tab:TensorBlocks.Table} {prog:List Code}
  {a:RollKernel.Recipe .rect (2*k) (4*k+1)} {ex:FieldCPU.Joined.Exits}
  {resume halt:Nat} {init front:List Code}

def words (t:TensorBlocks.Table):Nat:=
  3+(size (launch t)+1)+3+24+64+(size (cmd t true)+1)+(size (cmd t false)+1)+3

def finishPc (t:TensorBlocks.Table) (p:Nat):Nat:=
  WordAudit.Sweep.span t (nextPc t (p+3)+3+24)+(size (cmd t false)+1)

def sectionAt (t:TensorBlocks.Table) (p:Nat):List Code:=
  Pocket.keep++(engine t (p+3) (finishPc t p)++Pocket.recall)

theorem endEngine (t:TensorBlocks.Table) (p:Nat):
    p+3+(engine t (p+3) (finishPc t p)).length=finishPc t p:=by
  have reg:regs.length=3:=rfl
  have axes (q:Nat):(Forest.code q).length=24:=rfl
  have width (q r:Nat):(core t q r).length=64:=rfl
  simp only [engine,source,block,List.length_append,FieldCPU.place,List.length_map,StencilCode.length,
    List.length_singleton,reg,axes,width,finishPc,WordAudit.Sweep.span,call,Bool.false_eq_true,
    ite_false,nextPc]
  omega

theorem finishWords (t:TensorBlocks.Table) (p:Nat):
    finishPc t p+3=p+words t:=by
  simp only [finishPc,WordAudit.Sweep.span,call,Bool.false_eq_true,ite_false,nextPc,words]
  omega

theorem lengthSection (t:TensorBlocks.Table) (p:Nat):
    (sectionAt t p).length=words t:=by
  simp only [sectionAt,List.length_append,show Pocket.keep.length=3 from rfl,
    show Pocket.recall.length=3 from rfl]
  have:=endEngine t p
  have:=finishWords t p
  omega

theorem placedSection (site:At pc (sectionAt tab pc) prog) (cap:Small b (pc+words tab)):
    Section b tab pc (finishPc tab pc) prog:=by
  have span:nextPc tab (pc+3)+91≤finishPc tab pc:=by
    simp only [finishPc,WordAudit.Sweep.span,call,Bool.false_eq_true,ite_false]
    omega
  have fee:=finishWords tab pc
  have advance:pc+3≤nextPc tab (pc+3):=Nat.le_add_right _ _
  unfold sectionAt at site
  obtain ⟨a,v⟩:=site.split (show Pocket.keep.length=3 from rfl)
  obtain ⟨m,q⟩:=v.split rfl
  rw [endEngine] at q
  have first:=a.lines (show Pocket.keep.length=3 from rfl) (cap.down (by omega))
  have last:=q.lines (show Pocket.recall.length=3 from rfl) (cap.down (by omega))
  refine ⟨⟨first.cap,first.line⟩,?_,⟨last.cap,last.line⟩⟩
  obtain ⟨f,s,h,e⟩:=m
  rw [e,←List.append_assoc,h]
  exact layout tab f s (cap.down (by rw [←h];omega))

def withSweep (a:RollKernel.Recipe .rect (2*k) (4*k+1)) (ex:FieldCPU.Joined.Exits)
    (resume halt:Nat) (init:List Code):=
  init++sectionAt a.tab (clockStart a ex resume halt init).length

theorem extended (a:RollKernel.Recipe .rect (2*k) (4*k+1)) (ex:FieldCPU.Joined.Exits)
    (resume halt:Nat) (init:List Code):
    clockStart a ex resume halt (withSweep a ex resume halt init)=
      clockStart a ex resume halt init++sectionAt a.tab (clockStart a ex resume halt init).length:=
  computed_append .. 

theorem suffix (entry:pc=(clockStart a ex resume halt init).length)
    (next:front=clockStart a ex resume halt (withSweep a ex resume halt init))
    (placed:front<+:prog) (limit:front.length≤n) (cap:Small b n):
    Section b a.tab pc (finishPc a.tab pc) prog ∧ front.length=finishPc a.tab pc+3 ∧
    finishPc a.tab pc+3≤n ∧ WordAudit.Sweep.span a.tab (nextPc a.tab (pc+3)+3+24)≤n ∧ pc+3≤n:=by
  rw [extended,←entry] at next
  have size:front.length=pc+words a.tab:=by rw [next,List.length_append,lengthSection,←entry]
  have s:At pc (sectionAt a.tab pc) prog:=by
    obtain ⟨back,r⟩:=placed
    exact ⟨_,back,entry,by rw [←List.append_assoc,←next,r]⟩
  have fee:=finishWords a.tab pc
  have len:=endEngine a.tab pc
  refine ⟨placedSection s (cap.down (by omega)),by omega,by omega,?_,by omega⟩
  unfold finishPc at fee;omega
open WordRAM.Native.Flow (Dry prints)
theorem drySection (t:TensorBlocks.Table) (p:Nat):Dry (sectionAt t p):=by
  simp [sectionAt,Pocket.keep,Pocket.recall,engine,regs,source,Forest.code,block,
    core,head,tail,gather,extract,Low32.Flat.Trie.route,prints]
#print axioms drySection
#print axioms suffix
end WordAudit.Sweep.Seed
-- WordAuditBindSectionSite.lean
namespace WordAudit.Sweep.Seed
open WordRAM WordRAM.Native WordRAM.FieldCPU.Repair.Reseat
open WordBootWiredImage (clockStart Tail)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter
set_option maxHeartbeats 3000000
set_option maxRecDepth 7200
variable {b k pc n before stop resume halt terminal done alt:Nat}
  {prog extra front init middle back:List Code} {tail₀:Tail}
  {a:RollKernel.Recipe .rect (2*k) (4*k+1)} {ex:FieldCPU.Joined.Exits}

theorem mountedSection (first:before=(clockStart a ex resume halt init).length)
    (prev:front=clockStart a ex resume halt (withSweep a ex resume halt init))
    (entry:pc=Large.start a.tab front+33)
    (place:terminal=pc+middle.length) (dst:done=returnPc a (terminal+9)+2)
    (program:prog=Campus.mounted a ex resume halt alt tail₀ (withSweep a ex resume halt init) middle extra back)
    (pre:WordRAM.Address.static (WordRAM.FieldCPU.erase prog)≤n) (cap:Small b n):
    Section b a.tab before (finishPc a.tab before) prog ∧
    front.length=finishPc a.tab before+3 ∧ finishPc a.tab before+3≤n ∧
    WordAudit.Sweep.span a.tab (nextPc a.tab (before+3)+3+24)≤n ∧ before+3≤n:=by
  obtain ⟨⟨post,e⟩,_,_,_,_,_,hi,_⟩:=Campus.bridge front prev entry place dst program pre cap
  obtain ⟨t,p⟩:=Large.begins a.tab front (middle++post)
  have sub:front<+:prog:=by
    rw [e,p,Large.head,List.append_assoc]
    exact ⟨_,rfl⟩
  refine suffix first prev sub ?_ cap
  unfold Large.start Large.after at entry
  rw [Large.headLen] at entry
  omega
#print axioms mountedSection
end WordAudit.Sweep.Seed
-- WordAuditBindPost.lean
namespace WordAudit.Clock.Bind
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6500
variable {b f pc n D N i j k:Nat} {s t u:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}


open WordRAM.Native.Low32
open WordBootAuxCPU (atPC)
open Lean.Grind ForestLine.Executable ParityCode
variable {h:Nat} {P:Type} [IntModule P] [LE P] [DecidableLE P] {r:Frontline F P}
  {U:File b} {δ α β:State b f} {name:Nat→Nat} 


open Agenda (shift)
open WordRAM.Native.Low32.Deck (Given Result Colors)
open Pane (address)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]



variable {m:Nat}

open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open WordClockMin (task)
open Agenda Agenda.Shelf
open RollCode (Tape)
open PortChart.Exit PortChart.Exit.RoundState.Rotor
variable {X:Tape F} {x:Sheet F P} {g:Nat}


open Agenda.Carousel
open WordRAM.FieldCPU
open WordRAM.Native.Alarm (ReadyClock)
open PortController (grand)
open ParityPrice
open Native.Virtual.Feed (Quoted rows)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter (Large.receipt)
open Native.Virtual (vector prices)
variable {V:Store} {M:Nat→Int} {K l t₀ w h₀:Nat} {L₀ R₀:Nat→Nat}
  {u₀:Input F P} {sc:Scalars P} {A:Virtual.Feed.Map}  {H₀:File b}
local notation "s₀" => Agenda.shift D N

open WordRAM.FieldCPU.Repair.Reseat (At)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter
variable {Y:File b} {limit:Nat}
local notation "num₀" => WordRAM.Native.Virtual.Feed.rows s₀ N
local notation "vv" => vector V L₀ R₀
local notation "mm" => prices M L₀ R₀


open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Grid)

open StencilPort (header)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (imageAt backPc)
variable {tab:TensorBlocks.Table}


open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Continued wiredKey)
open PortBill (physical)


open RollCode (pack)
open StencilStartup (directory)
open WordRAM.FieldCPU.Repair.Reseat (Dock seedHeap)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full (startAt)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (berth)
open StencilRelink (Buffer)
open WordAudit.Clock.Cap (Engine)
variable {a:RollKernel.Recipe .rect (2*k) (4*k+1)}
 {B:Ctrl F P} {top p:Nat} {S:FiveStore.Store F}

open WordRelative WordOrbit
open WordRAM.FieldCPU.Repair.Reseat
open WordBootWiredImage (clockStart Tail)
open FieldCPU.Gauss (high arena)
variable {J:PortChart.Job F P} {weights:Ix b→Word b}
    {y:Sheet F P} {L G:PortLedger.Record} {bill:Bill} {ac:Ready sc J.u x}
    {send₀ end₀:Nat→Nat} {ex:Joined.Exits} {resume halt alt terminal done:Nat}
    {tail₀:Tail} {init extra back front:List Code}

local notation "sz₃" => physical (Input.n (PortChart.Job.u J))
local notation "D₃" => arena (RollKernel.Recipe.tab a) J
local notation "sh₃" => Agenda.shift D₃ sz₃
local notation "num₃" => WordRAM.Native.Virtual.Feed.rows sh₃ sz₃
local notation "head₃" => header (RollKernel.Recipe.tab a)


open Fine (schedule missFee)
open Native.Alarm (Ground)
open WordAudit (blockWidth blockCount)
open Repair.Reseat.SeedStage.Full (roomAt)

open WordAudit.Sweep WordAudit.Sweep.Pocket WordAudit.Sweep.Seed
variable {before after:Nat}
local notation "wg" => FiveBound.width (Input.n (PortChart.Job.u J))
local notation "debit" => n+Seed.work sz₃+x.line.width*StencilShearOne.fee (RollKernel.Recipe.tab a) wg

theorem clockPost
    (firstPc:before=(clockStart a ex resume halt init).length)
    (prev:front=clockStart a ex resume halt (Seed.withSweep a ex resume halt init))
    (entry:pc=Large.start a.tab front+33)
    (place:terminal=pc+(mountedAt a.tab pc).length) (dst:done=returnPc a (terminal+9)+2)
    (program:prog=Campus.mounted a ex resume halt alt tail₀ (Seed.withSweep a ex resume halt init) (mountedAt a.tab pc)
      (Origin.upgrade++(Campus.exit a done++extra)) back)
    (track:Tracked J.u x L)
    (act:Accounts sc J.u x (vv) (mm) (Consult.Track.Flow.Grow.digits J.u) num₃ send₀ end₀)
    (book:Quoted sc J.u x A H₀ (Consult.Track.Flow.Grow.digits J.u) m t₀ w K sh₃ sz₃ V M L₀ R₀)
    (boot:Start prog J.u (pack B X before) n)
    (hdr:J.header=head₃) (hi:high J≤X.ix (head₃+1))
    (buf:Buffer a.tab S sz₃ wg D₃ X)
    (dir:Pane.Directory b n D₃ sz₃ X x.line A.name)
    (num:X.ix 1=sz₃)
    (scale:Seal.kept D₃ sz₃ J.u X)
    (model:WordField.Model x.line A.name top S) (fit:top≤sz₃)
    (en:Enabled a.tab sc J.u x) (step:Debit ac L y G bill)
    (ticks:bill.ticks=1)
    (co:Const H.env)
    (price₀:Virtual.StateOf H V M m t₀ w K L₀ R₀ (num₃)) (hit:atReg H.env .hit m)
    (s:Supply H.main J.N x send₀ end₀)
    (surface:Surface H.main J.N x A.name)
    (live:Chrono.Relay.Live H.main J.N x.line.desk.s)
    (mark:Chrono.Tint.Marker.Stored H.main x.line)
    (al:Atlas (Ordinary.lower b C (pack B X before)) D₃ J.N (grand J.u))
    {W₀:Nat} (input:WordSize.Axis.Integers sc J.u W₀)
    (main:WordSize.maxPrice J.u W₀≤K) (advance:ac.step=some y)
    (space:Linear.RoomFor b 4 1 K w 1 1)
    (rDim:t₀=FieldCPU.Gift.Restore.highRows J.u) (priceFit:m≤sh₃) (blk:w=blockWidth (grand J.u))
    (room:Small b ((debit)+headroom a J.u t₀ w)):
    ∃TT j₀ h Z V' M' τ Y YY,
      Run C (FieldCPU.env C J.u weights) prog (FieldCPU.state C H (pack B X before)) (.step ⟨τ,Z⟩) (j₀+h) ∧
      j₀≤Seed.total a.tab wg sz₃+420 ∧
      FiveStore.width TT=FiveStore.width S ∧
      Clocked a C prog J sc x y B A.name send₀ end₀ top m K (debit+headroom a J.u t₀ w)
        (done+16+35+551) V V' M M' TT Y τ Z ∧
      Pocket.Protected H.main YY ∧
      (∀p i j,Small b p→Small b i→Small b j→notClock p i j→
        get Z.main .gram p i j=get YY .gram p i j) ∧
      At (done+16+35+551) extra prog ∧
      h+clockBank a J.u (missFee J.u t₀ w) y ≤
        clockBank a J.u (missFee J.u t₀ w) x+service a J.u t₀ w:=by
  have sp:Small b (debit):=room.down (Nat.le_add_right _ _)
  obtain ⟨loc,next,atEnd,place₀,first⟩:=Seed.mountedSection firstPc prev entry place dst program
    boot.prog (sp.down (show n≤debit by omega))
  have width:sz₃≤64*wg*wg:=(FieldCPU.span J.u.n).2
  obtain ⟨XX,TT,YY,j₀,run,cost,start,dim,endAt,supply,state',hit',surf,d,atlas,ptr,num',seal',field,buf',frame,protect,aux⟩:=
    sweepInto C weights loc atEnd place₀ first boot sp hdr hi buf width dir num scale model fit en step ticks co price₀ hit s surface live mark al
  rw [←next] at start atlas run
  have lim:∀i∈WordOrbit.Address.axes x,A.name i<J.N:=fun i hi=>Nat.lt_of_lt_of_le (model.lt i hi) fit
  obtain ⟨h,Z,V',M',τ,Y,path,proof⟩:=
    calendarRun (C:=C) (weights:=weights) prev entry place dst program start hdr dim endAt supply en step ticks track act
      book state' hit' surf d lim atlas ptr num' seal' field fit buf' input main advance space priceFit blk room
  obtain ⟨table,base,cst,gr,last,focus,res,old,pos,ending,boot',lower,seen,sel,_,extraAt,same,price⟩:=proof
  obtain ⟨_,hi',_,_,_,sealY,surfaceY,supplyY,dirY,_,_⟩:=
    afterClock J.legal ac track rfl rfl fit field lim d seal' endAt surf supply gr ending lower same room
      (Nat.le_add_right _ _) X before
  have len:FiveStore.width TT=FiveStore.width S:=
    buf'.live.count.symm.trans ((frame.fixed 9 (by decide)).trans buf.live.count)
  rw [pos] at boot' lower
  rw [rDim,blk] at table
  exact ⟨TT,j₀,h,Z,V',M',τ,Y,YY.main,run.append path,cost,len,
    ⟨pos,boot',lower,seen,ending,field,dirY,hi',sealY,fit,surfaceY,supplyY,table,base,cst,
      last,focus,res,old,sel⟩,protect,gr,extraAt,price⟩
#print axioms clockPost
end WordAudit.Clock.Bind
-- WordAuditBindDockAt.lean
namespace WordAudit.Clock.Bind
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6500
variable {b f pc n D N i j k:Nat} {s t u:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}


open WordRAM.Native.Low32
open WordBootAuxCPU (atPC)
open Lean.Grind ForestLine.Executable ParityCode
variable {h:Nat} {P:Type} [IntModule P] [LE P] [DecidableLE P] {r:Frontline F P}
  {U:File b} {δ α β:State b f} {name:Nat→Nat} 


open Agenda (shift)
open WordRAM.Native.Low32.Deck (Given Result Colors)
open Pane (address)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]



variable {m:Nat}

open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open WordClockMin (task)
open Agenda Agenda.Shelf
open RollCode (Tape)
open PortChart.Exit PortChart.Exit.RoundState.Rotor
variable {X:Tape F} {x:Sheet F P} {g:Nat}


open Agenda.Carousel
open WordRAM.FieldCPU
open WordRAM.Native.Alarm (ReadyClock)
open PortController (grand)
open ParityPrice
open Native.Virtual.Feed (Quoted rows)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter (Large.receipt)
open Native.Virtual (vector prices)
variable {V:Store} {M:Nat→Int} {K l t₀ w h₀:Nat} {L₀ R₀:Nat→Nat}
  {u₀:Input F P} {sc:Scalars P} {A:Virtual.Feed.Map} {mapping:Coord→Option Nat} {H₀:File b}
local notation "s₀" => Agenda.shift D N

open WordRAM.FieldCPU.Repair.Reseat (At)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter
variable {Y:File b} {limit:Nat}
local notation "num₀" => WordRAM.Native.Virtual.Feed.rows s₀ N
local notation "vv" => vector V L₀ R₀
local notation "mm" => prices M L₀ R₀


open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Grid)

open StencilPort (header)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (imageAt backPc)
variable {tab:TensorBlocks.Table}


open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Continued wiredKey)
open PortBill (physical)


open RollCode (pack)
open StencilStartup (directory)
open WordRAM.FieldCPU.Repair.Reseat (Dock seedHeap)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full (startAt)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (berth)
open StencilRelink (Buffer)
open WordAudit.Clock.Cap (Engine)
variable {a:RollKernel.Recipe .rect (2*k) (4*k+1)}
 {B:Ctrl F P} {top p:Nat} {S:FiveStore.Store F}

open WordRelative WordOrbit
open WordRAM.FieldCPU.Repair.Reseat
open WordBootWiredImage (clockStart Tail)
open FieldCPU.Gauss (high arena)
variable {J:PortChart.Job F P} {weights:Ix b→Word b}
    {y:Sheet F P} {L G:PortLedger.Record} {bill:Bill} {ac:Ready sc J.u x}
    {send₀ end₀:Nat→Nat} {ex:Joined.Exits} {resume halt alt terminal done:Nat}
    {tail₀:Tail} {init extra back front:List Code}

local notation "sz₃" => physical (Input.n (PortChart.Job.u J))
local notation "D₃" => arena (RollKernel.Recipe.tab a) J
local notation "sh₃" => Agenda.shift D₃ sz₃
local notation "num₃" => WordRAM.Native.Virtual.Feed.rows sh₃ sz₃
local notation "head₃" => header (RollKernel.Recipe.tab a)


open Fine (schedule missFee)
open Native.Alarm (Ground)
open WordAudit (blockWidth blockCount)
open Repair.Reseat.SeedStage.Full (roomAt)

open WordAudit.Sweep WordAudit.Sweep.Pocket WordAudit.Sweep.Seed
variable {before after:Nat}
local notation "wg" => FiveBound.width (Input.n (PortChart.Job.u J))

open Consult.Track.Flow (Flags)
open Consult.Track.Flow.Grow (Standing)
open Reentry (ReadyFile)
open Bias.Pay.Cycle (headCode Rooted)
open Consult.Cross (Weak)
open FieldCPU.Gift.Restore (highWidth highRows)
open Consult (Display)
open WordOrbit.Address (axes)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter.Large (fetchTag)
variable {Q:WordRAM.Native.Consult.Roster.Slots} {D₀:Nat→Nat}
  {pc₁ rise meet:Nat}
local notation "rh₄" => highRows (PortChart.Job.u J)
local notation "wh₄" => highWidth (PortChart.Job.u J)
local notation "finish₄" => Send.closedPc a (Send.probePc (RollKernel.Recipe.tab a) pc₁)
variable {r:WordAudit.Tick F P}
local notation "debit" => n+Seed.work sz₃+x.line.width*StencilShearOne.fee (RollKernel.Recipe.tab a) wg

def reserveDispatch (a:RollKernel.Recipe .rect (2*k) (4*k+1)) (u:Input F P):=
  Seed.work (physical u.n)+physical u.n*StencilShearOne.fee a.tab (FiveBound.width u.n)+
    headroom a u (highRows u) (highWidth u)
def dispatchSpend (a:RollKernel.Recipe .rect (2*k) (4*k+1)) (u:Input F P):=
  1+Seed.total a.tab (FiveBound.width u.n) (physical u.n)+420+10

theorem dockAt {d q dest:Nat}
    (firstPc:before=(clockStart a ex resume halt init).length)
    (prev:front=clockStart a ex resume halt (Seed.withSweep a ex resume halt init))
    (entry:pc=Large.start a.tab front+33)
    (place:terminal=pc+(mountedAt a.tab pc).length) (dst:done=returnPc a (terminal+9)+2)
    (spot:pc₁=done+16+35+551+extra.length)
    (program:prog=Send.assembledClock a d ex resume halt alt q dest rise before
      (Seed.withSweep a ex resume halt init) (mountedAt a.tab pc)
      (Origin.upgrade++(Campus.exit a done++extra)) back)
    (track:Tracked J.u x L) (advance:ac.step=some y) (paid:Debit ac L y G bill)
    (issue:Issued J.u x bill L G r)
    (atDock:Send.Dock C prog a.tab J.u sc x B X (finish₄+3) H name S Q V M D₀ L₀ R₀ n top m K)
    (hdr:J.header=head₃) (hi:high J≤X.ix (head₃+1))
    (lo:m≤sh₃)
    (cap:Small b (n+reserveDispatch a J.u))
    (neg:x.line.desk.meet=none) (none:x.line.desk.discover=none)
    (quiet:Send.Quiet a.tab sc J.u x name H H₀ A V M L₀ R₀ m K)
    {W₀:Nat} (input:WordSize.Axis.Integers sc J.u W₀)
    (main:WordSize.maxPrice J.u W₀≤K)
    (space:Linear.RoomFor b 4 1 K wh₄ 1 1)
    (weights:Ix b→Word b):
    bill.ticks=1 ∧ (∃TT j₀ h Z V' M' τ Y YY,
      Run C (FieldCPU.env C J.u weights) prog (FieldCPU.state C H (pack B X (finish₄+3))) (.step ⟨τ,Z⟩) (1+(j₀+h)) ∧
      j₀≤Seed.total a.tab wg sz₃+420 ∧
      FiveStore.width TT=FiveStore.width S ∧
      Clocked a C prog J sc x y B name (Large.fetchTag H.main 1) (Large.fetchTag H.main 0) top m K
        (debit+headroom a J.u rh₄ wh₄) (done+16+35+551) V V' M M' TT Y τ Z ∧
      Pocket.Protected H.main YY ∧
      (∀p i j,Small b p→Small b i→Small b j→notClock p i j→
        get Z.main .gram p i j=get YY .gram p i j) ∧
      At (done+16+35+551) (extra++Send.block a pc₁ rise before) prog ∧
      h+clockBank a J.u (missFee J.u rh₄ wh₄) y ≤
        clockBank a J.u (missFee J.u rh₄ wh₄) x+service a J.u rh₄ wh₄):=by
  have ticks:bill.ticks=1:=by
    have zero:x.line.next=Option.none:=by simp [Frontline.next,neg,none]
    cases paid.event with
    | edit h _=>rw [zero] at h;contradiction
    | join h _ _ _=>rw [neg] at h;contradiction
    | rise _ h=>rw [none] at h;contradiction
    | pulse | release=>rfl
  refine ⟨ticks,?_⟩
  let init₁:=Seed.withSweep a ex resume halt init
  let middle:=mountedAt a.tab pc
  let through:=Origin.upgrade++(Campus.exit a done++extra)
  have pos₀:pc=Large.start a.tab (clockStart a ex resume halt init₁)+33:=by rw [entry,prev]
  obtain ⟨sp,body₀⟩:=Send.calendarPos d q dest rise before alt extra back pos₀ place dst
  obtain ⟨_,_,_,branch,_⟩:=Send.onClock a d ex resume halt alt q dest rise before init₁ middle through back
  have pos₁:(Send.campusFront a ex resume halt alt init₁ middle through).length=pc₁:=sp.trans spot.symm
  have body:prog=Campus.mounted a ex resume halt alt (Send.goTail a d q dest) init₁ middle
      (Origin.upgrade++(Campus.exit a done++(extra++Send.block a pc₁ rise before))) back:=by
    rw [←pos₁]; exact program.trans body₀
  rw [←program,pos₁] at branch
  have sn:Small b n:=cap.down (Nat.le_add_right _ _)
  have landing:before≤n:=by
    have ob:=Seed.mountedSection firstPc prev entry place dst body atDock.start.prog sn
    exact Nat.le_trans (Nat.le_add_right _ 3) ob.2.2.2.2
  have fit:finish₄+3+1≤n:=by
    obtain ⟨l,z,e,t⟩:=branch
    have ft:=atDock.fits
    rw [t,List.length_append,List.length_append] at ft
    simp only [List.length_cons,List.length_nil] at ft
    change finish₄+3=l.length at e
    omega
  have boot:Start prog J.u (pack B X before) n:=
    ⟨⟨landing,atDock.start.moves.2⟩,atDock.start.prog,atDock.start.rows,atDock.start.pairs,atDock.start.columns⟩
  have jump:Run C (FieldCPU.env C J.u weights) prog (FieldCPU.state C H (pack B X (finish₄+3)))
      (.step (FieldCPU.state C H (pack B X before))) 1:=
    .one (WordBootAuxCPU.jumpAt (σ:=Ordinary.lower b C (pack B X (finish₄+3))) (H:=H)
      (dest:=before) (sn.down (show finish₄+3≤n by omega))
      ((branch.lines (n:=1) rfl (sn.down fit)).line 0 (show 0<1 by decide)))
  have atlas:Atlas (Ordinary.lower b C (pack B X before)) D₃ J.N (grand J.u):=
    atDock.atlas.keep (fun _ _ _=>rfl)
  have model:WordField.Model x.line A.name top S:=by rw [quiet.names];exact atDock.res.post.model
  have d:Pane.Directory b n D₃ sz₃ X x.line A.name:=by rw [quiet.names];exact atDock.res.post.dir
  have len:x.line.width≤sz₃:=by
    obtain ⟨_,active⟩:=track
    have l:x.line.width≤6*grand J.u:=(ac.state.bounded active).2
    have a:32*grand J.u≤sz₃:=atDock.atlas.small
    omega
  have room:Small b (debit+headroom a J.u rh₄ wh₄):=by
    have e:=Nat.mul_le_mul_right (StencilShearOne.fee a.tab wg) len
    unfold reserveDispatch at cap
    exact cap.down (by omega)
  obtain ⟨T,j,h,Z,V',M',τ,Y,YY,path,fee,wid,post,keep,tags,site,credit⟩:=
    clockPost (C:=C) (weights:=weights) firstPc prev entry place dst body track quiet.accounts quiet.quote
      boot hdr hi atDock.buf d atDock.buf.live.factors.dim atDock.res.post.archive model atDock.res.post.small
      atDock.res.post.en paid ticks quiet.constants quiet.state quiet.head quiet.supply quiet.surf
      atDock.res.post.live atDock.res.mark atlas input main advance space rfl lo rfl room
  rw [quiet.names] at post
  exact ⟨T,j,h,Z,V',M',τ,Y,YY,jump.append path,fee,wid,post,keep,tags,site,credit⟩
#print axioms dockAt
end WordAudit.Clock.Bind
-- WordAuditBindShortCap.lean
namespace WordRAM.FieldCPU.Trie
open Lean.Grind Native Native.Low32.Flat Ordinary ParityCode StencilCode Probe
open RollCode (Tape pack)
set_option maxHeartbeats 1500000
set_option maxRecDepth 6300
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f n A N i j : Nat} {u:Input F P} {X Y:Tape F} {x:Ctrl F P} {C:Codec F f}
  {S:File b} {weights:Ix b→Word b}
  {front back:List Code}


open PortChart (Job)
open StencilPort (header)
open FieldCPU.Gauss (high arena)
open PortController (grand)
variable {D:Job F P} {T:TensorBlocks.Table} {h B:Nat}
  {σ:Ordinary.State b f}


def floorSpace (J:Job F P) := J.header+8+3*J.N+J.N*J.N
theorem overlay (J:Job F P) (hdr:J.header=header T) :
    arena T J + 96*J.N≤floorSpace J:=by
  have e:J.N≥128:=by
    have l:=J.legal.1
    have s:=J.legal.2.1
    have k:=J.even
    unfold Job.N
    omega
  have h:=Nat.mul_le_mul_right J.N e
  change header T+8+3*J.N+96*J.N≤_
  unfold floorSpace
  omega
theorem roomThin (big:4≤D.u.m) (hdr:D.header=header T) :
    256≤D.N ∧ 2000*grand D.u+10≤64*D.N ∧
    arena T D+64*D.N+8+800*grand D.u≤rootAt (header T) D.N ∧
    rootAt (header T) D.N=arena T D+96*D.N ∧
    startAt (header T) D.N+3*D.N≤WordRAM.FieldCPU.Trie.floorSpace D := by
  have le:=D.legal.2.1
  have q:256≤D.N:=by unfold Job.N;omega
  have b:32*grand D.u≤D.N:=by
    unfold Job.N grand ParityPriceDigits.count
    unfold Input.n at le ⊢
    omega
  have e:=Nat.mul_le_mul_right D.N q
  have addr:arena T D=header T+8+3*D.N:=rfl
  unfold startAt rootAt floorSpace
  omega


theorem launchThin (sc:Scalars P) (C:Codec F f) (S:File b) (weights:Ix b→Word b)
    (front back:List Code) (ret:Nat) (pre:Start (link front (project (header T)) ret back) D.u (pack x X front.length) n)
    (big:4≤D.u.m) (hdr:D.header=header T) (dim:X.ix (header T)=D.N)
    (endAt:WordRAM.FieldCPU.Trie.floorSpace D≤X.ix (header T+1)) (budget:Small b (n+(1428*D.N+343))) :
    ∃Y t, t≤1428*D.N+344 ∧ Board (header T) D.N X Y ∧
      Native.Run C ⟨image b C D.u,weights⟩ (link front (project (header T)) ret back)
        (state C S (pack x X front.length)) (.step (state C S (pack x Y ret))) t ∧
      Open (rootAt (header T) D.N) (startAt (header T) D.N) D.N (lower b C (pack x Y ret)) := by
  have a:=roomThin big hdr
  have top:X.ix (header T+1)≤n:=pre.moves.2 _
  have fit:Small b (startAt (header T) D.N+66*D.N):=budget.down (by omega)
  obtain ⟨Y,ev,h⟩:=layout (tiny T) (by omega) dim
  obtain ⟨j,l,_,e⟩:=FieldCPU.run sc C S weights front back ret ev pre budget
  exact ⟨_,_,by omega,h,e,provided h (tiny T) (by omega) fit⟩



end WordRAM.FieldCPU.Trie


namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)






namespace Roster.Journal
open Ingest (Config Incoming Same bit)
open PortEpoch.Physical.Sparse (reals hitCuts)
open WordOrbit.Packed (flip)
open Source (contactAt)
open ParityConnectGate (turn swapGate popLength)
open ParityBud (ends pop)
open ParityPeelPass (Gate)
open ParityBare (stay)
variable {H : Harvest F P} {B : List Nat} {routes : Nat→List Nat}

open ParityLayout (dr dc)
open WordOrbit.Packed (Dense renew)

variable {c : Cursor sc u}

open Codegen (Billable)
open Flat (atAxis)
variable {d p q l : Nat} {e a₀ a₁ : Expr} {xs ys : List Nat} {f : Nat→Nat} {pick : Nat→Bool}



open Carry.Switch.Residual (Dues)
variable {N : Nat}



variable {g z' : Mem b} {e₀ e₁ : Expr} {k' : Nat}

open WordOrbit.Stamp (Patch Birth rest charge)
variable {W : Books P} {loss : Option Nat} {gate : Option (Birth F P)}

open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open WordBootAuxCPU (atPC)
variable {f₀ : Nat} {C : Codec F f₀} {I : InputROM b f₀} {σ : Ordinary.State b f₀}
    {file : File b} {prog : List Code} {pc : Nat}
open PortBill (physical)
open WordRelative.Source (Reach)
open Chrono Chrono.Tint ParityUnits
variable {tick : WordAudit.Tick F P} {rel : Bool}
namespace Meter
open WordClockMin (falling)
open Ingest (dir)
open Alarm (capLegs)
open WordAudit.Clock.Cap (queue)
variable {e₂ : Expr}
open Flat.Trie
open Probe (index Lines)
open WordAudit.Clock.Cap (Mirrored View)
variable {A D₀:Nat→Nat} {base root:Nat} {τ:Ordinary.State b f₀}

open Alarm (Ground Label)
open WordClockMin (role hgt)
variable {V:Store} {M:Nat→Int} {dec:Coord→Option Nat}


namespace Large
open FieldCPU.Trie (Open project rootAt startAt Board)
open FieldCPU (link Start state)
open FieldCPU.Gauss (high arena)
open StencilPort (header)
open RollCode (pack)
variable {J:PortChart.Job F P} {X:RollCode.Tape F} {orig:ParityCode.Ctrl F P}
    {front back:List Code} {weights:Ix b→Word b}



theorem nativeThin (C:Codec F f₀) (file:File b) (weights:Ix b→Word b)
    (front back:List Code) (pre:Start (block T front back) J.u (pack orig X front.length) n)
    (big:4≤J.u.m) (hdr:J.header=header T) (dim:X.ix (header T)=J.N)
    (endAt:WordRAM.FieldCPU.Trie.floorSpace J≤X.ix (header T+1)) (budget:Small b (n+(1428*J.N+343)))
    (wide:Small b (after T front.length+83))
    (s:Supply file.main J.N x A D₀)
    (a:Ready sc J.u x) (act:Accounts sc J.u x V M dec m A D₀) (fit:m≤64*J.N) :
    ∃Y y τ U q,Run C ⟨Ordinary.image b C J.u,weights⟩ (block T front back)
        (state C file (pack orig X front.length)) (.step ⟨τ,U⟩) q ∧
      q≤allowance J.N x ∧ τ.pc.val=after T front.length+83 ∧
      Board (header T) J.N X Y ∧ Chrono.Frame file.main y 8 18 ∧ Same y U.main 5 4 1 ∧
      Screen (startAt (header T) J.N) (3*J.N)
        (lower b C (pack orig Y (after T front.length))) τ (before file J.N U.main) U ∧
      index τ 19=J.N ∧ Flat.Trie.Wide.Cabin (rootAt (header T) J.N) (startAt (header T) J.N) J.N τ U ∧
      View sc J.u x τ dec m V M (name x (startAt (header T) J.N)) ∧ Mirrored τ J.N x := by
  let d:=after T front.length
  obtain ⟨Y,t,le,layout,run,base⟩:=FieldCPU.Trie.launchThin sc C file weights
    front (place d++back) d pre big hdr dim endAt budget
  have addr:(lower b C (pack orig Y d)).pc.val=d:=idx_eq (show Small b d from wide.down (by unfold d;omega))
  have bound:=FieldCPU.Trie.roomThin big hdr
  obtain ⟨y,τ,U,q,e,l,p,extra⟩:=generate (C:=C) (I:=⟨Ordinary.image b C J.u,weights⟩) (installed T front back wide)
    addr base s a act (by omega)
  exact ⟨_,_,_,_,_,run.append e,by unfold allowance;omega,p,layout,extra⟩



end Large
end Meter
end Roster.Journal
end Salary
end WordRAM.Native.Low32


namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 700000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)






namespace Roster.Journal
open Ingest (Config Incoming Same bit)
open PortEpoch.Physical.Sparse (reals hitCuts)
open WordOrbit.Packed (flip)
open Source (contactAt)
open ParityConnectGate (turn swapGate popLength)
open ParityBud (ends pop)
open ParityPeelPass (Gate)
open ParityBare (stay)
variable {H : Harvest F P} {B : List Nat} {routes : Nat→List Nat}

open ParityLayout (dr dc)
open WordOrbit.Packed (Dense renew)

variable {c : Cursor sc u}

open Codegen (Billable)
open Flat (atAxis)
variable {d p q l : Nat} {e a₀ a₁ : Expr} {xs ys : List Nat} {f : Nat→Nat} 



open Carry.Switch.Residual (Dues)
variable {N : Nat}



variable {g z' : Mem b} {e₀ e₁ : Expr} {k' : Nat}

open WordOrbit.Stamp (Patch Birth rest charge)
variable {W : Books P} {loss : Option Nat} {gate : Option (Birth F P)}

open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open WordBootAuxCPU (atPC)
variable {f₀ : Nat} {C : Codec F f₀} {I : InputROM b f₀} {σ : Ordinary.State b f₀}
    {file : File b} {prog : List Code} {pc : Nat}
open PortBill (physical)
open WordRelative.Source (Reach)
open Chrono Chrono.Tint ParityUnits
variable {tick : WordAudit.Tick F P} {rel : Bool}
namespace Meter
open WordClockMin (falling)
open Ingest (dir)
open Alarm (capLegs)
open WordAudit.Clock.Cap (queue)
variable {e₂ : Expr}
open Flat.Trie
open Probe (index Lines)
open WordAudit.Clock.Cap (Mirrored View)
variable {A D₀:Nat→Nat} {base root:Nat} {τ:Ordinary.State b f₀}

open Alarm (Ground Label)
open WordClockMin (role hgt)
variable {V:Store} {M:Nat→Int} {dec:Coord→Option Nat}


namespace Large
open FieldCPU.Trie (Open project rootAt startAt Board)
open FieldCPU (link Start state)
open FieldCPU.Gauss (high arena)
open StencilPort (header)
open RollCode (pack)
variable {J:PortChart.Job F P} {X:RollCode.Tape F} {orig:ParityCode.Ctrl F P}
    {front back:List Code} {weights:Ix b→Word b}


open WordAudit.Clock.Cap (Engine)
variable {w₀ K alt:Nat} {U:File b}

open Alarm (ReadyClock)

open FiveIndexCost (depth)



open Probe (set set_ok set_index setpc)





open FieldCPU.Trie (indexAt)




theorem Held.shownThin (a:Held T J.N X τ orig C) (e:WordRAM.FieldCPU.Trie.floorSpace J≤X.ix (header T+1))
    (big:4≤J.u.m) (hdr:J.header=header T)
    (l:FieldCPU.Arena.Low τ n) : FieldCPU.Arena.Shown C orig T J.N (arena T J) X τ n:=by
  have r:=FieldCPU.Trie.roomThin big hdr
  refine ⟨?_,a.data,a.out,fun _ _=>l _⟩
  intro i m p
  apply a.keep i m
  unfold FieldCPU.Arena.pinned at p
  omega


end Large
end Meter
end Roster.Journal
end Salary
end WordRAM.Native.Low32


namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 550000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)






namespace Roster.Journal
open Ingest (Config Incoming Same bit)
open PortEpoch.Physical.Sparse (reals hitCuts)
open WordOrbit.Packed (flip)
open Source (contactAt)
open ParityConnectGate (turn swapGate popLength)
open ParityBud (ends pop)
open ParityPeelPass (Gate)
open ParityBare (stay)
variable {H : Harvest F P} {B : List Nat} {routes : Nat→List Nat}

open ParityLayout (dr dc)
open WordOrbit.Packed (Dense renew)

variable {c : Cursor sc u}

open Codegen (Billable)
open Flat (atAxis)
variable {d p q l : Nat} {e a₀ a₁ : Expr} {xs ys : List Nat} {f : Nat→Nat} 



open Carry.Switch.Residual (Dues)
variable {N : Nat}



variable {g z' : Mem b} {e₀ e₁ : Expr} {k' : Nat}

open WordOrbit.Stamp (Patch Birth rest charge)
variable {W : Books P} {loss : Option Nat} {gate : Option (Birth F P)}

open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open WordBootAuxCPU (atPC)
variable {f₀ : Nat} {C : Codec F f₀} {I : InputROM b f₀} {σ : Ordinary.State b f₀}
    {file : File b} {prog : List Code} {pc : Nat}
open PortBill (physical)
open WordRelative.Source (Reach)
open Chrono Chrono.Tint ParityUnits
variable {tick : WordAudit.Tick F P} {rel : Bool}
namespace Meter
open WordClockMin (falling)
open Ingest (dir)
open Alarm (capLegs)
open WordAudit.Clock.Cap (queue)
variable {e₂ : Expr}
open Flat.Trie
open Probe (index Lines)
open WordAudit.Clock.Cap (Mirrored View)
variable {A D₀:Nat→Nat} {base root:Nat} {τ:Ordinary.State b f₀}

open Alarm (Ground Label)
open WordClockMin (role hgt)
variable {V:Store} {M:Nat→Int} {dec:Coord→Option Nat}


namespace Large
open FieldCPU.Trie (Open project rootAt startAt Board)
open FieldCPU (link Start state)
open FieldCPU.Gauss (high arena)
open StencilPort (header)
open RollCode (pack)
variable {J:PortChart.Job F P} {X:RollCode.Tape F} {orig:ParityCode.Ctrl F P}
    {front back:List Code} {weights:Ix b→Word b}


open WordAudit.Clock.Cap (Engine)
variable {w₀ K alt:Nat} {U:File b}

open Alarm (ReadyClock)

open FiveIndexCost (depth)



open Probe (set set_ok set_index setpc)





open FieldCPU.Trie (indexAt)






theorem backedThin (C:Codec F f₀) (file:File b) (weights:Ix b→Word b)
    (front back:List Code) (pre:Start (launch T front back alt) J.u (pack orig X front.length) n)
    (big:4≤J.u.m) (hdr:J.header=header T) (dim:X.ix (header T)=J.N)
    (endAt:WordRAM.FieldCPU.Trie.floorSpace J≤X.ix (header T+1)) (budget:Small b (n+(1428*J.N+343)))
    (wide:Small b (after T front.length+106)) (empty:Small b alt)
    (s:Supply file.main J.N x A D₀)
    (a:ReadyClock sc J.u x) (act:Accounts sc J.u x V M dec m A D₀) (fit:m≤64*J.N)
    (engine:Engine sc J.u file dec K m r w₀ V M) :
    ∃Y τ U q,Run C ⟨Ordinary.image b C J.u,weights⟩ (launch T front back alt)
        (state C file (pack orig X front.length)) (.step ⟨τ,U⟩) q ∧
      q≤tariff J.N r w₀ x ∧ outcome sc J.u x (after T front.length+83) alt τ dec m V M ∧
      Board (header T) J.N X Y ∧ Exact file U
        (lower b C (pack orig Y (after T front.length))) τ J.N (startAt (header T) J.N) ∧
      index τ 19=J.N ∧ Engine sc J.u U dec K m r w₀ V M ∧ Backed file U := by
  let suffix:=choose (after T front.length+83) alt++back
  obtain ⟨Y,y,Z,H,q,e,l,p,fr,mark,tape,screen,length,_,view,mirror⟩:=
    nativeThin C file weights front suffix pre big hdr dim endAt budget (wide.down (by omega)) s a.1 act fit
  have eng:=kept engine mark tape screen
  have loc:=screened (assigned T front back alt wide)
  obtain ⟨τ,U,t,walk,bill,result,f,last⟩:=pick (C:=C) (I:=⟨Ordinary.image b C J.u,weights⟩)
    loc p empty a eng length view mirror
  obtain ⟨ev,safe⟩:=Scratch.replay walk
  exact ⟨_,_,_,_,e.append ev,Nat.add_le_add l bill,result,fr,
    ⟨⟨y,H,mark,tape,screen.aux,safe⟩,
      fun j sj r a b c t=>(f.keep _ sj r a).trans (screen.keep _ sj (by omega) b c t),
      f.data.trans screen.data,f.out.trans screen.out⟩,
    (f.keep 19 (wide.down (by omega)) (by decide) (by decide)).trans length,last,⟨H,fun a ne=>(tape.other _ ne).trans (mark.other _ ne),
      screen.aux,screen.signed _ (by decide) (by decide) (by decide) (by decide),
      screen.signed _ (by decide) (by decide) (by decide) (by decide),
      screen.signed _ (by decide) (by decide) (by decide) (by decide),safe⟩⟩


theorem triedThin (C:Codec F f₀) (file:File b) (weights:Ix b→Word b)
    (front back:List Code) (pre:Start (image T front back alt) J.u (pack orig X front.length) n)
    (hdr:J.header=header T) (dim:X.ix (header T)=J.N)
    (endAt:WordRAM.FieldCPU.Trie.floorSpace J≤X.ix (header T+1)) (budget:Small b (n+(1428*J.N+343)))
    (wide:Small b (after T front.length+109)) (empty:Small b alt)
    (s:Supply file.main J.N x A D₀)
    {a:Ready sc J.u x} (en:Enabled T sc J.u x) (step:Debit a D y E bill)
    (ticks:bill.ticks=1) (track:Tracked J.u x D)
    (act:Accounts sc J.u x V M dec m A D₀) (fit:m≤64*J.N)
    (engine:Engine sc J.u file dec K m r w₀ V M) :
    ∃Y σ τ U q,Run C ⟨Ordinary.image b C J.u,weights⟩ (image T front back alt)
        (state C file (pack orig X front.length)) (.step ⟨τ,U⟩) q ∧
      q≤6*grand J.u*WordAudit.Clock.tax J.u r w₀+3 ∧
      parked sc J.u x.pre (after T front.length+83) alt τ dec m V M ∧
      Board (header T) J.N X Y ∧ Exact file U
        (lower b C (pack orig Y (after T front.length))) σ J.N (startAt (header T) J.N) ∧
      Aside σ τ ∧ index τ 19=J.N ∧ Engine sc J.u U dec K m r w₀ V M ∧ Backed file U := by
  obtain ⟨ok,src,ac⟩:=swept en step ticks s act
  obtain ⟨Y,σ,U,q,e,l,res,f,g,h,t⟩:=backedThin C file weights front (stash++back) pre en.big hdr dim
    endAt budget (wide.down (by omega)) empty src ok ac fit engine
  obtain ⟨τ,j,ev,le,out,fr⟩:=park e (linked T front back alt wide) (wide.down (by omega)) res
  have sz:=WordAudit.sizes en.legal
  have bound:=WordSize.tickets a track
  have fee:tariff J.N r w₀ x.pre≤6*grand J.u*WordAudit.Clock.tax J.u r w₀:=
    paid (x:=x.pre) (N:=J.N) sz.1 sz.2.2 bound r w₀
  exact ⟨Y,σ,τ,U,j,ev,le.trans (Nat.add_le_add_right (l.trans fee) _),out,f,g,fr,
    (fr.keep 19 (wide.down (by omega)) (by decide)).trans h,t⟩



end Large
end Meter
end Roster.Journal
end Salary
end WordRAM.Native.Low32


namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 500000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)






namespace Roster.Journal
open Ingest (Config Incoming Same bit)
open PortEpoch.Physical.Sparse (reals hitCuts)
open WordOrbit.Packed (flip)
open Source (contactAt)
open ParityConnectGate (turn swapGate popLength)
open ParityBud (ends pop)
open ParityPeelPass (Gate)
open ParityBare (stay)
variable {H : Harvest F P} {B : List Nat} {routes : Nat→List Nat}

open ParityLayout (dr dc)
open WordOrbit.Packed (Dense renew)

variable {c : Cursor sc u}

open Codegen (Billable)
open Flat (atAxis)
variable {d p q l : Nat} {e a₀ a₁ : Expr} {xs ys : List Nat} {f : Nat→Nat} 



open Carry.Switch.Residual (Dues)
variable {N : Nat}



variable {g z' : Mem b} {e₀ e₁ : Expr} {k' : Nat}

open WordOrbit.Stamp (Patch Birth rest charge)
variable {W : Books P} {loss : Option Nat} {gate : Option (Birth F P)}

open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open WordBootAuxCPU (atPC)
variable {f₀ : Nat} {C : Codec F f₀} {I : InputROM b f₀} {σ : Ordinary.State b f₀}
    {file : File b} {prog : List Code} {pc : Nat}
open PortBill (physical)
open WordRelative.Source (Reach)
open Chrono Chrono.Tint ParityUnits
variable {tick : WordAudit.Tick F P} {rel : Bool}
namespace Meter
open WordClockMin (falling)
open Ingest (dir)
open Alarm (capLegs)
open WordAudit.Clock.Cap (queue)
variable {e₂ : Expr}
open Flat.Trie
open Probe (index Lines)
open WordAudit.Clock.Cap (Mirrored View)
variable {A D₀:Nat→Nat} {base root:Nat} {τ:Ordinary.State b f₀}

open Alarm (Ground Label)
open WordClockMin (role hgt)
variable {V:Store} {M:Nat→Int} {dec:Coord→Option Nat}


namespace Large
open FieldCPU.Trie (Open project rootAt startAt Board)
open FieldCPU (link Start state)
open FieldCPU.Gauss (high arena)
open StencilPort (header)
open RollCode (pack)
variable {J:PortChart.Job F P} {X:RollCode.Tape F} {orig:ParityCode.Ctrl F P}
    {front back:List Code} {weights:Ix b→Word b}


open WordAudit.Clock.Cap (Engine)
variable {w₀ K alt:Nat} {U:File b}

open Alarm (ReadyClock)

open FiveIndexCost (depth)



open Probe (set set_ok set_index setpc)





open FieldCPU.Trie (indexAt)




variable {W:RollCode.Tape F} {v₀ v₁ v₂:Ordinary.State b f₀} {p₀:Nat}



theorem proceedThin (C:Codec F f₀) (file:File b) (weights:Ix b→Word b)
    (front back:List Code) (pre:Start (program T front back) J.u (pack orig X front.length) n)
    (hdr:J.header=header T) (dim:X.ix (header T)=J.N)
    (endAt:WordRAM.FieldCPU.Trie.floorSpace J≤X.ix (header T+1)) (budget:Small b (n+(1428*J.N+348)))
    (wide:Small b (start T front+33))
    (s:Supply file.main J.N x A D₀)
    {a:Ready sc J.u x} (en:Enabled T sc J.u x) (step:Debit a D y E bill)
    (ticks:bill.ticks=1) (track:Tracked J.u x D)
    (act:Accounts sc J.u x V M dec m A D₀) (fit:m≤64*J.N)
    (engine:Engine sc J.u file dec K m r w₀ V M) :
    ∃τ U q,Run C ⟨Ordinary.image b C J.u,weights⟩ (program T front back)
        (state C file (pack orig X front.length)) (.step ⟨τ,U⟩) q ∧
      q≤6*grand J.u*WordAudit.Clock.tax J.u r w₀+14 ∧
      τ.pc.val=start T front+33 ∧ receipt sc J.u x.pre τ dec m V M ∧
      Held T J.N X τ orig C ∧
      FieldCPU.Arena.Shown C orig T J.N (arena T J) X τ (n+q) ∧
      index τ 19=J.N ∧ index τ 8=X.ix 8 ∧ index τ 27=X.ix 27 ∧ Engine sc J.u U dec K m r w₀ V M ∧
      Supply U.main J.N x A D₀ ∧ Backed file U ∧
      (∃σ₀ σ₁:Ordinary.State b f₀,Exact file U σ₀ σ₁ J.N (startAt (header T) J.N)) ∧
      (∀i,Small b i→41≤i→i<header T→index τ i=X.ix i) := by

  have lo:=ceiling T
  obtain ⟨j,l,z,r₁⟩:=prefixRun (T:=T) (orig:=orig) (X:=X) sc C file weights front back pre (budget.down (by omega))
  have p:(pocket X).ix (header T)=J.N:= (unchangedPocket _ (by omega)).trans dim
  have highY:WordRAM.FieldCPU.Trie.floorSpace J≤(pocket X).ix (header T+1):=by rw [unchangedPocket _ (by omega)];exact endAt
  have wd:Small b (start T front+26):=wide.down (Nat.add_le_add_left (by decide) _)
  have we:Small b (start T front+28):=wide.down (Nat.add_le_add_left (by decide) _)
  have budget':Small b (n+j+(1428*J.N+343)):=budget.down (by omega)
  obtain ⟨W,v₀,v₁,U,d,r₂,a₂,o₂,p₂,q₂,s₂,h₂,t₂,bk⟩:=
    triedThin (T:=T) (J:=J) (orig:=orig) (X:=pocket X) (alt:=start T front+28)
      C file weights (head front) (finish (start T front)++back) z hdr p highY
      budget' wd we s en step ticks track act fit engine
  have cap:Small b 35:=budget.down (by omega)
  have size:∀i,Small b (X.ix i):=fun i=>budget.down (Nat.le_trans (pre.moves.2 i) (by omega))
  obtain ⟨τ,i,r₃,a₃,p₃,e₃,h₃,d₃,b₃,c₃,ret⟩:=settleKeep
    (pc:=start T front) (p₀:=after T (head front).length) (I:=⟨Ordinary.image b C J.u,weights⟩)
    (T:=T) (orig:=orig) (C:=C) (X:=X) (W:=W) (v₀:=v₀) (v₁:=v₁)
    (line T front back wide) cap size o₂ p₂ q₂ s₂ h₂
  have all:Run C ⟨Ordinary.image b C J.u,weights⟩ (program T front back)
      (state C file (pack orig X front.length)) (.step ⟨τ,U⟩) (j+(d+i)):=
    r₁.append (r₂.append r₃)
  have lv:FieldCPU.Arena.Low (lower b C (pack orig X front.length)) n:=
    FieldCPU.Arena.init (C:=C) (b:=b) pre
  have tv:FieldCPU.Arena.Low τ (n+(j+(d+i))):= FieldCPU.Arena.bound (C:=C)
    (s:=state C file (pack orig X front.length)) (t:=⟨τ,U⟩)
    (q:=program T front back) lv pre.prog all
  have vis:=Held.shownThin (J:=J) h₃ endAt en.big hdr tv
  have valid:=Exact.supply q₂ s a (budget.down (by omega)) (budget.down (by omega))
  exact ⟨τ,U,_,all,by omega,p₃,e₃,h₃,vis,d₃,b₃,c₃,t₂,valid,bk,⟨_,_,q₂⟩,ret⟩


end Large
end Meter
end Roster.Journal
end Salary
end WordRAM.Native.Low32



#print axioms WordRAM.Native.Low32.Salary.Roster.Journal.Meter.Large.proceedThin
-- WordAuditBindShortClock.lean
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)






namespace Roster.Journal
open Ingest (Config Incoming Same bit)
open PortEpoch.Physical.Sparse (reals hitCuts)
open WordOrbit.Packed (flip)
open Source (contactAt)
open ParityConnectGate (turn swapGate popLength)
open ParityBud (ends pop)
open ParityPeelPass (Gate)
open ParityBare (stay)
variable {H : Harvest F P} {B : List Nat} {routes : Nat→List Nat}

open ParityLayout (dr dc)
open WordOrbit.Packed (Dense renew)

variable {c : Cursor sc u}

open Codegen (Billable)
open Flat (atAxis)
variable {d p q l : Nat} {e a₀ a₁ : Expr} {xs ys : List Nat} {f : Nat→Nat} 



open Carry.Switch.Residual (Dues)
variable {N : Nat}



variable {g z' : Mem b} {e₀ e₁ : Expr} {k' : Nat}

open WordOrbit.Stamp (Patch Birth rest charge)
variable {W : Books P} {loss : Option Nat} {gate : Option (Birth F P)}

open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open WordBootAuxCPU (atPC)
variable {f₀ : Nat} {C : Codec F f₀} {I : InputROM b f₀} {σ : Ordinary.State b f₀}
    {file : File b} {prog : List Code} {pc : Nat}
open PortBill (physical)
open WordRelative.Source (Reach)
open Chrono Chrono.Tint ParityUnits
variable {tick : WordAudit.Tick F P} {rel : Bool}
namespace Meter
open WordClockMin (falling)
open Ingest (dir)
open Alarm (capLegs)
open WordAudit.Clock.Cap (queue)
variable {e₂ : Expr}
open Flat.Trie
open Probe (index Lines)
open WordAudit.Clock.Cap (Mirrored View)
variable {A D₀:Nat→Nat} {base root:Nat} {τ:Ordinary.State b f₀}

open Alarm (Ground Label)
open WordClockMin (role hgt)
variable {V:Store} {M:Nat→Int} {dec:Coord→Option Nat}


namespace Large
open FieldCPU.Trie (Open project rootAt startAt Board)
open FieldCPU (link Start state)
open FieldCPU.Gauss (high arena)
open StencilPort (header)
open RollCode (pack)
variable {J:PortChart.Job F P} {X:RollCode.Tape F} {orig:ParityCode.Ctrl F P}
    {front back:List Code} {weights:Ix b→Word b}


open WordAudit.Clock.Cap (Engine)
variable {w₀ K alt:Nat} {U:File b}

open Alarm (ReadyClock)

open FiveIndexCost (depth)



open Probe (set set_ok set_index setpc)





open FieldCPU.Trie (indexAt)




open FieldCPU.Repair.Reseat (Dock Between Localized Span reserve seedHeap)
open WordAudit.Clock.Heap.Seed (Wired firstNode)
open WordClockMin (pair)
open StencilRelink (Buffer)
open FiveBound (width)

variable {recipe:RollKernel.Recipe .rect (2*k) (4*k+1)} {S:FiveStore.Store F}
   {top len z:Nat} {names:Nat→Nat} {lhs rhs:Nat→Nat} {rows:Nat} {V₀:Store} {M₀:Nat→Int}

open WordAudit.Foreign.Weave (OnHeader Surface)
open WordAudit.Clock.Agenda.Shelf (Atlas)
open Probe (Lines)
local notation "yard₀" => arena (RollKernel.Recipe.tab recipe) J


theorem openThin (C:Codec F f₀) (file:File b) (weights:Ix b→Word b)
    (front back:List Code)
    (pre:Start (program recipe.tab front back) J.u (pack orig X front.length) n)
    (hdr:J.header=header recipe.tab) (dim:X.ix (header recipe.tab)=J.N)
    (endAt:WordRAM.FieldCPU.Trie.floorSpace J≤X.ix (header recipe.tab+1)) (budget:Small b (n+(1428*J.N+348)))
    (wide:Small b (start recipe.tab front+33))
    (s:Supply file.main J.N x A D₀)
    {a:Ready sc J.u x} (en:Enabled recipe.tab sc J.u x) (step:Debit a D y E bill)
    (ticks:bill.ticks=1) (track:Tracked J.u x D)
    (act:Accounts sc J.u x V M dec m A D₀) (fit:m≤64*J.N)
    (engine:Engine sc J.u file dec K m r w₀ V M)
    (price:Virtual.StateOf file V₀ M₀ rows r w₀ K lhs rhs m)
    (hit:atReg file.env .hit rows)

    (surf:Surface file.main J.N x names)
    (dir:Pane.Directory b n (yard₀) J.N X x.line names)
    (lim:∀i∈axes x,names i<J.N)
    (intro:Lines b (start recipe.tab front+33) WordAudit.Clock.Bind.flags (program recipe.tab front back))
    (view:Atlas (lower b C (pack orig X front.length)) (yard₀) J.N (grand J.u)):
    ∃δ Z q,Run C ⟨Ordinary.image b C J.u,weights⟩ (program recipe.tab front back)
        (state C file (pack orig X front.length)) (.step ⟨δ,Z⟩) q ∧ q≤costBound J.u r w₀+2 ∧
      δ.pc.val=start recipe.tab front+33+2 ∧ receipt sc J.u x.pre δ dec m V M ∧
      Held recipe.tab J.N X δ orig C ∧
      FieldCPU.Arena.Shown C orig recipe.tab J.N (yard₀) X δ (n+q) ∧
      OnHeader δ X (yard₀) J.N ∧ Atlas δ (yard₀) J.N (grand J.u) ∧
      Deck.Given δ Z (yard₀) J.N x.pre.line names ∧ Const Z.env ∧
      Virtual.StateOf Z V₀ M₀ rows r w₀ K lhs rhs m ∧ atReg Z.env .hit rows ∧
      ReadyClock sc J.u x.pre ∧ Pane.Directory b n (yard₀) J.N X x.pre.line names ∧
      Supply Z.main J.N x A D₀ ∧ CapShared file Z ∧
      (∀i,41≤i→i≤50→index δ i=X.ix i):=by
  obtain ⟨τ,U,q,e,l,pos,res,kept,vis,_,ei,tw,eng,src,bk,eq,pin⟩:=
    proceedThin (J:=J) (T:=recipe.tab) (X:=X) (orig:=orig) C file weights front back pre hdr dim
      endAt budget wide s en step ticks track act fit engine
  have fee:q≤costBound J.u r w₀:=l
  have both:=bk.keep price hit (budget.down (by omega))
  have frame:Between (lower b C (pack orig X front.length)) τ
      (header recipe.tab) (rootAt (header recipe.tab) J.N):=by
    intro i lo hi sm
    rw [kept.keep _ sm (.inr (.inr (.inl ⟨lo,hi⟩))),FieldCPU.Trie.indexAt sm
      (budget.down (Nat.le_trans (pre.moves.2 i) (by omega)))]

  have num:0<J.N:=by have:=view.small;have:=view.okay;omega
  have spacing:header recipe.tab≤(yard₀):=by
    change header recipe.tab≤header recipe.tab+8+3*J.N;omega
  have bound:rootAt (header recipe.tab) J.N=(yard₀)+96*J.N:=by
    change header recipe.tab+8+99*J.N=header recipe.tab+8+3*J.N+96*J.N;omega
  have space:Small b ((yard₀)+60*J.N):=budget.down (by have:=dir.hi;omega)
  have on:OnHeader τ X (yard₀) J.N:=by
    intro i a z
    exact kept.keep i (space.down (by omega)) (by omega)
  have plan:Atlas τ (yard₀) J.N (grand J.u):=by
    apply view.keep
    intro i lo hi
    have s₁:=WordAudit.Clock.Agenda.Shelf.small _ view.okay
    have s₂:=view.small
    unfold WordAudit.Clock.Agenda.Shelf.links at hi
    unfold WordAudit.Clock.Agenda.Shelf.cells at lo hi
    exact frame _ (by omega) (by omega) (space.down (by omega))
  have small:Small b 66:=budget.down (by omega)
  obtain ⟨σ₀,σ₁,original⟩:=eq
  obtain ⟨_,_,trail,clock⟩:=WordAudit.Clock.Bind.cleared en step ticks
  have d:=WordAudit.Clock.Bind.sweptDir dir trail
  have paint:=WordAudit.Clock.Bind.colors surf s original trail small
  have now:=WordAudit.Clock.Bind.givenAt d space on (fun i v=>lim i (by rw [trail.structural.2.2.2.1] at v;exact v)) paint
  obtain ⟨r₃,co,place⟩:=WordAudit.Clock.Bind.resetFlags (H:=U) (C:=C) (I:=⟨Ordinary.image b C J.u,weights⟩) intro pos small
  refine ⟨go τ _,WordAudit.Clock.Bind.litFile U,_,e.append r₃,Nat.add_le_add_right fee _,place,?_,?_,?_,on,?_,?_,co,
    WordAudit.Clock.Bind.litState both.1,both.2,clock,d,src,?_,?_⟩
  · exact res.keep (small.down (by decide)) (fun _ _ _ _=>rfl)
  · exact ⟨kept.keep,kept.data,kept.out⟩
  · exact ⟨vis.keep,vis.data,vis.out,fun i l=>Nat.le_trans (vis.low i l) (by omega)⟩
  · exact plan.keep (fun _ _ _=>rfl)
  · exact ⟨now.low,now.extent,now.bound,now.ready,now.absent⟩
  · obtain ⟨g,J',h,v,a,e⟩:=original.shared
    refine ⟨g,J',h,v,a,?_⟩
    intro lane t i j k off
    have := e.bank lane t i j k off
    simpa only [File.bank,WordAudit.Clock.Bind.litFile,Flat.Freeze.setReg] using this
  intro i lo hi
  have sm:=small.down (show i≤66 by omega)
  by_cases off:i<header recipe.tab
  · exact pin i sm lo off
  exact kept.keep _ sm (by have:=view.small;have:=view.okay;omega)

end Large
end Meter
end Roster.Journal
end Salary
end WordRAM.Native.Low32

namespace WordAudit.Clock.Bind
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6500
variable {b f pc n D N i j k:Nat} {s t u:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}


open WordRAM.Native.Low32
open WordBootAuxCPU (atPC)
open Lean.Grind ForestLine.Executable ParityCode
variable {h:Nat} {P:Type} [IntModule P] [LE P] [DecidableLE P] {r:Frontline F P}
  {U:File b} {δ α β:State b f} {name:Nat→Nat} 


open Agenda (shift)
open WordRAM.Native.Low32.Deck (Given Result Colors)
open Pane (address)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]



variable {m:Nat}

open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open WordClockMin (task)
open Agenda Agenda.Shelf
open RollCode (Tape)
open PortChart.Exit PortChart.Exit.RoundState.Rotor
variable {X:Tape F} {x:Sheet F P} {g:Nat}


open Agenda.Carousel
open WordRAM.FieldCPU
open WordRAM.Native.Alarm (ReadyClock)
open PortController (grand)
open ParityPrice
open Native.Virtual.Feed (Quoted rows)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter (Large.receipt)
open Native.Virtual (vector prices)
variable {V:Store} {M:Nat→Int} {K l t₀ w h₀:Nat} {L₀ R₀:Nat→Nat}
  {u₀:Input F P} {sc:Scalars P} {A:Virtual.Feed.Map} {mapping:Coord→Option Nat} {H₀:File b}
local notation "s₀" => Agenda.shift D N

open WordRAM.FieldCPU.Repair.Reseat (At)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter
variable {Y:File b} {limit:Nat}
local notation "num₀" => WordRAM.Native.Virtual.Feed.rows s₀ N
local notation "vv" => vector V L₀ R₀
local notation "mm" => prices M L₀ R₀


open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Grid)

open StencilPort (header)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (imageAt backPc)
variable {tab:TensorBlocks.Table}


open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Continued wiredKey)
open PortBill (physical)


open RollCode (pack)
open StencilStartup (directory)
open WordRAM.FieldCPU.Repair.Reseat (Dock seedHeap)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full (startAt)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (berth)
open StencilRelink (Buffer)
open WordAudit.Clock.Cap (Engine)
variable {a:RollKernel.Recipe .rect (2*k) (4*k+1)}
 {B:Ctrl F P} {top p:Nat} {S:FiveStore.Store F}

open WordRelative WordOrbit
open WordRAM.FieldCPU.Repair.Reseat
open WordBootWiredImage (clockStart Tail)
open FieldCPU.Gauss (high arena)
variable {J:PortChart.Job F P} {weights:Ix b→Word b}
    {y:Sheet F P} {L G:PortLedger.Record} {bill:Bill} {ac:Ready sc J.u x}
    {send₀ end₀:Nat→Nat} {ex:Joined.Exits} {resume halt alt terminal done:Nat}
    {tail₀:Tail} {init extra back front:List Code}

local notation "sz₃" => physical (Input.n (PortChart.Job.u J))
local notation "D₃" => arena (RollKernel.Recipe.tab a) J
local notation "sh₃" => Agenda.shift D₃ sz₃
local notation "num₃" => WordRAM.Native.Virtual.Feed.rows sh₃ sz₃
local notation "head₃" => header (RollKernel.Recipe.tab a)



theorem boundsThin
    (hdr:J.header=header a.tab) (endAt:WordRAM.FieldCPU.Trie.floorSpace J≤X.ix (head₃+1))
    (en:Enabled a.tab sc J.u x) (track:Tracked J.u x L)
    (active:Ready sc J.u x)
    (mass:Small b (Repair.Reseat.reserve a J.u (seedHeap x.pre) (n+Carousel.calendar J.u x.pre t₀ w+8))):
    D₃+105*sz₃≤X.ix (head₃+1) ∧ x.pre.book.cs.length≤2*grand J.u ∧
      Small b (n+(1428*J.N+348)):=by
  have le:J.u.m≤J.u.n:=en.legal.2.1
  have big:=en.big
  have wide:105≤J.N:=by unfold PortChart.Job.N;omega
  refine ⟨Nat.le_trans ?_ endAt,?_,mass.down ?_⟩
  · have:=Nat.mul_le_mul_right J.N wide
    change header a.tab+8+3*J.N+105*J.N≤J.header+8+3*J.N+J.N*J.N
    omega
  · obtain ⟨_,p⟩:=track
    exact p.hist.place.bound p.hist.valid.final active.state.mounted.st.escrow.unique
  unfold Repair.Reseat.reserve Carousel.calendar
  dsimp only
  change n+(1428*physical J.u.n+348)≤_
  omega


theorem engagedThin
    (prev:front=clockStart a ex resume halt init)
    (entry:pc=Large.start a.tab front+33)
    (place:terminal=pc+(mountedAt a.tab pc).length) (dst:done=returnPc a (terminal+9)+2)
    (program:prog=Campus.mounted a ex resume halt alt tail₀ init (mountedAt a.tab pc) extra back)
    (pre:Start prog J.u (pack B X front.length) n)
    (hdr:J.header=header a.tab) (dim:X.ix head₃=J.N)
    (endAt:WordRAM.FieldCPU.Trie.floorSpace J≤X.ix (head₃+1)) (cap:Small b (n+(1428*J.N+348)))
    (s:Supply H.main J.N x send₀ end₀)
    (en:Enabled a.tab sc J.u x) (step:Debit ac L y G bill)
    (ticks:bill.ticks=1) (track:Tracked J.u x L)
    (act:Accounts sc J.u x (vv) (mm) mapping num₃ send₀ end₀)
    (book:Quoted sc J.u x A H₀ mapping m t₀ w K sh₃ sz₃ V M L₀ R₀)
    (price₀:Virtual.StateOf H V M m t₀ w K L₀ R₀ (num₃))
    (hit:atReg H.env .hit m)
    (surf:Surface H.main J.N x A.name)
    (dir:Pane.Directory b n D₃ J.N X x.line A.name)
    (lim:∀i∈WordOrbit.Address.axes x,A.name i<J.N)
    (view:Atlas (Ordinary.lower b C (pack B X front.length)) D₃ J.N (grand J.u))
    (ptr:X.ix (head₃+5)+sz₃=D₃) (num:X.ix 1=sz₃)
    (scale:Seal.kept D₃ sz₃ J.u X)
    (cuts:x.pre.book.cs.length≤2*grand J.u)
    (mass:Small b (Repair.Reseat.reserve a J.u (seedHeap x.pre) (n+Carousel.calendar J.u x.pre t₀ w+8)))
    (model:WordField.Model x.pre.line A.name top S) (fit:top≤sz₃)
    (hi:D₃+105*sz₃≤X.ix (head₃+1))
    (buf:Buffer a.tab S sz₃ (FiveBound.width J.u.n) D₃ X):
    ∃υ Y j,Run C (FieldCPU.env C J.u weights) prog (FieldCPU.state C H (pack B X front.length))
      (.step ⟨υ,Y⟩) j ∧ j+Transient.cost sz₃+24≤Carousel.calendar J.u x.pre t₀ w ∧
      Dock a C J.u prog S B X sc x.pre mapping num₃ t₀ w K (vv) (mm) A.name top
        (startAt D₃ sz₃) (Repair.Reseat.SeedStage.spanLen x.pre) D₃ terminal (terminal+9) (n+j) υ Y ∧
      Large.receipt sc J.u x.pre υ mapping (num₃) (vv) (mm) ∧
      Virtual.StateOf Y V M m t₀ w K L₀ R₀ (num₃) ∧ atReg Y.env .hit m ∧
      Transient.Vault υ D₃ sz₃ (grand J.u) ∧
      OnHeader υ X D₃ sz₃ ∧
      (∀i,41≤i→i≤50→index υ i=X.ix i) ∧
      (∀i,D₃+63*sz₃≤i→i<D₃+63*sz₃+2→index υ i=X.ix i) ∧
      Large.CapShared H Y ∧ Campus.Location a b terminal done alt prog extra ∧ done+16+35≤n ∧ alt≤n:=by
  obtain ⟨⟨post,e⟩,loc,small,location,space,altBound,size,wide⟩:=
    Campus.bridge front prev entry place dst program pre.prog (cap.down (by omega))
  obtain ⟨flags,save,body⟩:=mount loc small
  have raw:=book.equipped true true
  have engine:Engine sc J.u H mapping K num₃ t₀ w (vv) (mm):=
    ⟨price₀.table,raw.order,raw.covers,raw.size,raw.room⟩
  have room:num₃≤64*J.N:=by
    have d:3*sz₃≤D₃:=by unfold arena directory physical;omega
    have q:=(Agenda.separate D₃ sz₃ d).2.1
    have a₁:0<grand J.u:=view.okay
    have a₂:32*grand J.u≤sz₃:=view.small
    change sh₃+2*sz₃+1≤64*sz₃;omega
  have pre₀:=pre
  rw [entry] at flags
  rw [e] at pre₀ flags
  obtain ⟨δ,Z,q,r₀,c₀,pos,old,held,orig,on,al,g,co,state',hit',ready,d,_,shared,pin⟩:=
    Large.openThin (recipe:=a) (J:=J) (X:=X) (orig:=B) C H weights front _ pre₀
      hdr dim endAt cap wide s en step ticks track act room engine price₀ hit surf dir lim flags view
  rw [←e] at r₀
  rw [←entry] at pos
  obtain ⟨_,_,trail,_⟩:=cleared en step ticks
  have bound:∀i∈(task x.pre).xs,i<sz₃:=by
    intro i h
    change i∈x.pre.line.desk.shelf.axes at h
    rw [trail.structural.2.2.2.1] at h
    exact s.room i h
  have fee:=budgetExtra J.u x.pre t₀ w
  dsimp only at fee
  have atEnd:terminal=outputPc a.tab (startBody a.tab pc):=place.trans (mountedEnd ..)
  rw [atEnd] at size
  obtain ⟨υ,Y,j,r₁,c₁,dock,stamp',reg,amount,vault,out,keep,scale',U,still,washed⟩:=
    stored (C:=C) (I:=FieldCPU.env C J.u weights) body save pos held ptr num dim en.even scale pin
      ready en.legal cuts on d g co al old (quoted trail book) state' hit'
      (mass.down (by unfold Repair.Reseat.reserve;omega)) bound (Nat.le_add_right _ _) model fit
      (by omega) hi pre buf orig
  refine ⟨υ,Y,_,r₀.append r₁,by omega,?_,stamp',reg,amount,vault,out,keep,scale',shared.after still washed,
    location,space,altBound⟩
  rw [atEnd]
  simpa only [Nat.add_assoc,arena] using dock

end WordAudit.Clock.Bind

namespace WordAudit.Clock.Bind
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6500
variable {b f pc n D N i j k:Nat} {s t u:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}


open WordRAM.Native.Low32
open WordBootAuxCPU (atPC)
open Lean.Grind ForestLine.Executable ParityCode
variable {h:Nat} {P:Type} [IntModule P] [LE P] [DecidableLE P] {r:Frontline F P}
  {U:File b} {δ α β:State b f} {name:Nat→Nat} 


open Agenda (shift)
open WordRAM.Native.Low32.Deck (Given Result Colors)
open Pane (address)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]



variable {m:Nat}

open WordClockMin (task)
open Agenda Agenda.Shelf
open RollCode (Tape)
open PortChart.Exit PortChart.Exit.RoundState.Rotor
variable {X:Tape F} {x:Sheet F P} {g:Nat}


open Agenda.Carousel
open WordRAM.FieldCPU
open WordRAM.Native.Alarm (ReadyClock)
open PortController (grand)
open ParityPrice
open Native.Virtual.Feed (Quoted rows)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter (Large.receipt)
open Native.Virtual (vector prices)
variable {V:Store} {M:Nat→Int} {K l t₀ w h₀:Nat} {L₀ R₀:Nat→Nat}
  {u₀:Input F P} {sc:Scalars P} {A:Virtual.Feed.Map} {mapping:Coord→Option Nat} {H₀:File b}
local notation "s₀" => Agenda.shift D N

open WordRAM.FieldCPU.Repair.Reseat (At)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter
variable {Y:File b} {limit:Nat}
local notation "num₀" => WordRAM.Native.Virtual.Feed.rows s₀ N
local notation "vv" => vector V L₀ R₀
local notation "mm" => prices M L₀ R₀



open StencilPort (header)
variable {tab:TensorBlocks.Table}


open PortBill (physical)


open RollCode (pack)
open StencilStartup (directory)
open WordRAM.FieldCPU.Repair.Reseat (Dock seedHeap)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full (startAt)
open StencilRelink (Buffer)
open WordAudit.Clock.Cap (Engine)
variable {a:RollKernel.Recipe .rect (2*k) (4*k+1)}
 {B:Ctrl F P} {top p:Nat} {S:FiveStore.Store F}

open WordRelative WordOrbit
open WordRAM.FieldCPU.Repair.Reseat
open WordBootWiredImage (clockStart Tail)
open FieldCPU.Gauss (high arena)
variable {J:PortChart.Job F P} {weights:Ix b→Word b}
    {y:Sheet F P} {L G:PortLedger.Record} {bill:Bill} {ac:Ready sc J.u x}
    {send₀ end₀:Nat→Nat} {ex:Joined.Exits} {resume halt alt terminal done:Nat}
    {tail₀:Tail} {init extra back front:List Code}

local notation "sz₃" => physical (Input.n (PortChart.Job.u J))
local notation "D₃" => arena (RollKernel.Recipe.tab a) J
local notation "sh₃" => Agenda.shift D₃ sz₃
local notation "num₃" => WordRAM.Native.Virtual.Feed.rows sh₃ sz₃
local notation "head₃" => header (RollKernel.Recipe.tab a)


open Fine (schedule missFee)
open Native.Alarm (Ground)
open WordAudit (blockWidth blockCount)
open Repair.Reseat.SeedStage.Full (roomAt)

/-- A charged positive-tick path from the pre-cap image through a concrete
calendar construction, dispatch, origin installation and template recovery. -/


theorem calendarThin
    (prev:front=clockStart a ex resume halt init)
    (entry:pc=Large.start a.tab front+33)
    (place:terminal=pc+(mountedAt a.tab pc).length) (dst:done=returnPc a (terminal+9)+2)
    (program:prog=Campus.mounted a ex resume halt alt tail₀ init (mountedAt a.tab pc)
      (Origin.upgrade++(Campus.exit a done++extra)) back)
    (pre:Start prog J.u (pack B X front.length) n)
    (hdr:J.header=header a.tab) (dim:X.ix head₃=J.N)
    (endAt:WordRAM.FieldCPU.Trie.floorSpace J≤X.ix (head₃+1))
    (s:Supply H.main J.N x send₀ end₀)
    (en:Enabled a.tab sc J.u x) (step:Debit ac L y G bill)
    (ticks:bill.ticks=1) (track:Tracked J.u x L)
    (act:Accounts sc J.u x (vv) (mm) mapping num₃ send₀ end₀)
    (book:Quoted sc J.u x A H₀ mapping m t₀ w K sh₃ sz₃ V M L₀ R₀)
    (price₀:Virtual.StateOf H V M m t₀ w K L₀ R₀ (num₃))
    (hit:atReg H.env .hit m)
    (surf:Surface H.main J.N x A.name)
    (dir:Pane.Directory b n D₃ J.N X x.line A.name)
    (lim:∀i∈WordOrbit.Address.axes x,A.name i<J.N)
    (view:Atlas (Ordinary.lower b C (pack B X front.length)) D₃ J.N (grand J.u))
    (ptr:X.ix (head₃+5)+sz₃=D₃) (num:X.ix 1=sz₃)
    (scale:Seal.kept D₃ sz₃ J.u X)
    (model:WordField.Model x.pre.line A.name top S) (fit:top≤sz₃)
    (buf:Buffer a.tab S sz₃ (FiveBound.width J.u.n) D₃ X)

    {W₀:Nat} (input:WordSize.Axis.Integers sc J.u W₀)
    (main:WordSize.maxPrice J.u W₀≤K) (advance:ac.step=some y)
    (space:Linear.RoomFor b 4 1 K w 1 1)
    (priceFit:m≤sh₃) (blk:w=blockWidth (grand J.u))
    (room:Small b (n+headroom a J.u t₀ w)):
    ∃h Z V' M' τ Y,Run C (FieldCPU.env C J.u weights) prog
        (FieldCPU.state C H (pack B X front.length)) (.step ⟨τ,Z⟩) h ∧
      TripleTable Z V' M' (m+1) t₀ w K ∧ Origin.ReadyAt Z (m+1) ∧ Const Z.env ∧
      (∀p i j,Small b p→Small b i→Small b j→notClock p i j→
        get Z.main .gram p i j=get H.main .gram p i j) ∧
      get Z.main .gram 13 0 1=m ∧
      Bias.Focused sc J.u y V' M' mapping (m+1) m ∧
      Stitch.Resident sc (Ground J.u) V' M' mapping (m+1) m (WordClockMin.o y) ∧
      (∀l<m,V' l=V l ∧ M' l=M l) ∧
      τ.pc.val=done+16+35+551 ∧
      Buffer a.tab S sz₃ (FiveBound.width J.u.n) D₃ Y ∧
      Start prog J.u (pack B Y τ.pc.val) (n+headroom a J.u t₀ w) ∧
      Ordinary.lower b C (pack B Y τ.pc.val)=τ ∧ Atlas τ D₃ sz₃ (grand J.u) ∧
      Selected sc x.pre τ (-WordClockMin.o y) ∧ x.pre.time sc=some (WordClockMin.o x.pre-WordClockMin.o y) ∧
      At (done+16+35+551) extra prog ∧ sameAxis X Y D₃ sz₃ ∧
      h+clockBank a J.u (missFee J.u t₀ w) y ≤
        clockBank a J.u (missFee J.u t₀ w) x+service a J.u t₀ w:=by
  have dimW:w≤4*grand J.u:=by
    rw [blk]
    have e:=WordAudit.blockDims (WordAudit.sizes en.legal).1
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ e.1) e.2.2.2
  have cost:=ticket_le en step ticks track n t₀ w dimW
  have mass:Small b (Repair.Reseat.reserve a J.u (seedHeap x.pre)
      (n+Carousel.calendar J.u x.pre t₀ w+8)):=(room.down cost).down (by unfold ticket;omega)
  obtain ⟨hi,cuts,cap⟩:=boundsThin hdr endAt en track ac mass
  have prep:=engagedThin (weights:=weights) prev entry place dst program pre hdr dim endAt cap s
    en step ticks track act book price₀ hit surf dir lim view ptr num scale cuts mass model fit hi buf
  obtain ⟨h,Z,V',M',τ,Y,run,table,ready,constants,data,origin,focus,res,old,here,buf',startAt,
    eq,atlas,sel,amount,after,keep,bill⟩:=calendarTail pre cap en step ticks track book view ptr cuts
      hi prep (unitFee x) input main advance space priceFit blk (room.down cost)
  exact ⟨h,Z,V',M',τ,Y,run,table,ready,constants,data,origin,focus,res,old,here,buf',
    increase startAt cost,eq,atlas,sel,amount,after,keep,billed bill⟩


end WordAudit.Clock.Bind

#print axioms WordAudit.Clock.Bind.calendarThin
-- WordAuditBindShortSeed.lean
namespace WordAudit.Sweep.Seed
open Lean.Grind ParityCode ParityMachine ParityRectRun
open WordRAM WordRAM.Native WordRAM.Native.Low32 WordRAM.Ordinary
open RollCode (Tape pack setI)
open WordRAM.FieldCPU (state Start env)
open StencilRelink (Buffer Frame)
open StencilPort (header)
open StencilCode (Atom Runs straight after act iterate)
set_option maxHeartbeats 1400000
set_option maxRecDepth 7300
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f N D B n pc r i j k:Nat} {X Y:Tape F} {ctrl:Ctrl F P} {H J:File b}
  {C:Codec F f} {I:InputROM b f} {prog:List Native.Code}
  {tab:TensorBlocks.Table} {S:FiveStore.Store F} {w:Nat} {u:Input F P} {sc:Scalars P}

open WordRAM.FieldCPU.Arena (pinned preserve)
open WordRAM.FieldCPU.Trie (Full spare outside)
variable {stop:Nat} {weights:Ix b→Word b}

open ForestLine.Executable PortChart.Exit
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {x:RoundState.Rotor.Sheet F P} {top:Nat} {name:Nat→Nat}

open WordAudit.Foreign.Weave
open WordRAM.FieldCPU.Gauss (arena high)
open PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Chronicle
open PortLedger (Record)
open PortChart (Job)
variable {buf:Nat→Nat→Int} {job:Job F P} {d:Record} {z:Sheet F P}
  {T:FiveStore.Store F} {Z:Tape F}


open WordRAM.Native.Low32.Chrono (tracks)
open WordRAM.Native.Low32.Chrono.Tint (number)
local notation "nd" => PortChart.Job.N job
local notation "ptr₀" => arena tab job


open WordRAM.FieldCPU.DonorScan.Deck (Site)
open WordAudit.Sweep.Pocket
variable {w₀ r₀ a₀:Nat}



theorem unlockedThin (C:Codec F f) (weights:Ix b→Word b)
    (loc:Section b tab pc stop prog) (atEnd:stop+3≤n)
    (place:span tab (nextPc tab (pc+3)+3+24)≤n) (first:pc+3≤n)
    (boot:Start prog job.u (pack ctrl X pc) n) (sp:Small b (n+work nd+x.line.width*StencilShearOne.fee tab w))
    (hdr:job.header=StencilPort.header tab) (hi:WordRAM.FieldCPU.Trie.floorSpace job≤X.ix (StencilPort.header tab+1))
    (buffer:Buffer tab S nd w ptr₀ X)
    (dir:Pane.Directory b n ptr₀ nd X x.line name)
    (lim:∀i∈x.line.desk.shelf.axes,i<nd)
    (fit:top≤nd) (width:nd≤64*w*w)
    (m:Meta H.main nd x name) (model:WordField.Model x.line name top S)
    (r:Ready sc job.u x) (idle:x.line.next=none) (off:x.line.desk.meet=none)
    (co:Const H.env) (on₀:On H r₀ w₀ a₀):
    ∃Y T J k,Run C (env C job.u weights) prog (state C H (pack ctrl X pc))
      (.step (state C J (pack ctrl Y (stop+3)))) k ∧ k≤total tab w nd+420 ∧
      Start prog job.u (pack ctrl Y (stop+3)) (n+work nd+x.line.width*StencilShearOne.fee tab w) ∧
      Buffer tab T nd w ptr₀ Y ∧ WordRAM.FieldCPU.Trie.floorSpace job≤Y.ix (StencilPort.header tab+1) ∧
      Pane.Directory b n ptr₀ nd Y x.line name ∧
      Meta J.main nd x name ∧ WordField.Model x.pre.line name top T ∧
      Across nd ptr₀ X Y ∧ Protected H.main J.main ∧ J.aux=H.aux ∧
      On J r₀ w₀ a₀ ∧ Const J.env ∧ x.line.width≤nd:=by
  have h:=WordRAM.FieldCPU.Trie.overlay job hdr
  have ⟨a1,a2,a3⟩:=scale_ok job
  have cap:X.ix (StencilPort.header tab+1)≤n:=boot.moves.2 _
  obtain ⟨⟨i,opening,fee₁⟩,fr,key⟩:=Pocket.run (ctrl:=ctrl) (X:=X) C (env C job.u weights)
    loc.before co on₀
  let A:=Forest.modify H (deposit H.main r₀ w₀ a₀)
  have mid:Meta A.main nd x name:=(Protected.enter fr).stay co.space r m lim
  have next:=stepPC (ret:=pc+3) (j:=0) boot (by omega)
  obtain ⟨Y,T,J,k,xs,path,amt,rig,count,⟨Z,h₀,h₁,h₂⟩,patch,aux,topo,perm,len⟩:=
    direct (H:=A) C weights loc.go (by omega) place next sp buffer (by omega) width fit
      (mid.install lim) mid.surface.ledger.active model r idle off
  have saved:=patch.gr 29 (co.space.down (by decide)) 0 small_zero (.inl (by decide))
  have slot:Stored J.main r₀ w₀ a₀:=
    ⟨(saved _).trans key.first,(saved _).trans key.next,(saved _).trans key.last⟩
  obtain ⟨⟨l,closing,fee₂⟩,on₁,co₁⟩:=WordAudit.Sweep.Pocket.words (ctrl:=ctrl) (X:=Y) C (env C job.u weights)
    loc.afterward rig.cue.toConst slot
  have hv:=StencilQuiet.low tab
  have low:=StencilShearOne.big buffer
  have same:Across nd ptr₀ X Y:=by
    refine ⟨?_,?_⟩
    · intro i m p
      exact (h₂.eq _ (by omega)).trans (h₀.keep _ (by omega) (by omega) p)
    intro i q
    exact (h₂.eq _ (by omega)).trans (h₀.keep _ (by omega) (by omega) (by omega))
  have fresh:WordRAM.FieldCPU.Trie.floorSpace job≤Y.ix (StencilPort.header tab+1):=by
    have free:=buffer.live.free
    have apart:=buffer.live.apart
    have ptr:=buffer.ptr
    refine Nat.le_trans ?_ h₁.base
    rw [h₀.keep _ (by omega) (by omega) (by omega)]
    exact hi
  have dir₁:=Forest.directory (Y:=Y) dir (fun i lo up=>same.bound i (by omega) (by omega))
    lim len fit model.toIndexed
  exact ⟨Y,T,recovered J r₀ w₀ a₀,_,opening.append (path.append closing),by omega,
    stepPC (ret:=stop+3) (j:=0) (n:=n+work nd+x.line.width*StencilShearOne.fee tab w) rig.start (Nat.le_trans atEnd (by omega)),rig.buf,fresh,dir₁,mid.stay lim co.space r patch,rig.model,same,
    (Protected.enter fr).step patch,aux,on₁,co₁,len⟩


end WordAudit.Sweep.Seed

namespace WordAudit.Clock.Bind
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6500
variable {b f pc n D N i j k:Nat} {s t u:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}


open WordRAM.Native.Low32
open WordBootAuxCPU (atPC)
open Lean.Grind ForestLine.Executable ParityCode
variable {h:Nat} {P:Type} [IntModule P] [LE P] [DecidableLE P] {r:Frontline F P}
  {U:File b} {δ α β:State b f} {name:Nat→Nat} 


open Agenda (shift)
open WordRAM.Native.Low32.Deck (Given Result Colors)
open Pane (address)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]



variable {m:Nat}

open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open WordClockMin (task)
open Agenda Agenda.Shelf
open RollCode (Tape)
open PortChart.Exit PortChart.Exit.RoundState.Rotor
variable {X:Tape F} {x:Sheet F P} {g:Nat}


open Agenda.Carousel
open WordRAM.FieldCPU
open WordRAM.Native.Alarm (ReadyClock)
open PortController (grand)
open ParityPrice
open Native.Virtual.Feed (Quoted rows)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter (Large.receipt)
open Native.Virtual (vector prices)
variable {V:Store} {M:Nat→Int} {K l t₀ w h₀:Nat} {L₀ R₀:Nat→Nat}
  {u₀:Input F P} {sc:Scalars P} {A:Virtual.Feed.Map} {mapping:Coord→Option Nat} {H₀:File b}
local notation "s₀" => Agenda.shift D N

open WordRAM.FieldCPU.Repair.Reseat (At)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter
variable {Y:File b} {limit:Nat}
local notation "num₀" => WordRAM.Native.Virtual.Feed.rows s₀ N
local notation "vv" => vector V L₀ R₀
local notation "mm" => prices M L₀ R₀


open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Grid)

open StencilPort (header)

variable {tab:TensorBlocks.Table}



open PortBill (physical)


open RollCode (pack)
open StencilStartup (directory)
open WordRAM.FieldCPU.Repair.Reseat (Dock seedHeap)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full (startAt)

open StencilRelink (Buffer)
open WordAudit.Clock.Cap (Engine)
variable {a:RollKernel.Recipe .rect (2*k) (4*k+1)}
 {B:Ctrl F P} {top p:Nat} {S:FiveStore.Store F}

open WordRelative WordOrbit
open WordRAM.FieldCPU.Repair.Reseat
open WordBootWiredImage (clockStart Tail)
open FieldCPU.Gauss (high arena)
variable {J:PortChart.Job F P} {weights:Ix b→Word b}
    {y:Sheet F P} {L G:PortLedger.Record} {bill:Bill} {ac:Ready sc J.u x}
    {send₀ end₀:Nat→Nat} {ex:Joined.Exits} {resume halt alt terminal done:Nat}
    {tail₀:Tail} {init extra back front:List Code}

local notation "sz₃" => physical (Input.n (PortChart.Job.u J))
local notation "D₃" => arena (RollKernel.Recipe.tab a) J
local notation "sh₃" => Agenda.shift D₃ sz₃
local notation "num₃" => WordRAM.Native.Virtual.Feed.rows sh₃ sz₃
local notation "head₃" => header (RollKernel.Recipe.tab a)


open WordAudit.Sweep WordAudit.Sweep.Pocket WordAudit.Sweep.Seed
variable {before after:Nat}
local notation "wg" => FiveBound.width (Input.n (PortChart.Job.u J))
local notation "debit" => n+Seed.work sz₃+x.line.width*StencilShearOne.fee (RollKernel.Recipe.tab a) wg



theorem sweepThin
    (C:Codec F f) (weights:Ix b→Word b)
    (loc:Seed.Section b a.tab before after prog) (atEnd:after+3≤n)
    (place:WordAudit.Sweep.span a.tab (Seed.nextPc a.tab (before+3)+3+24)≤n) (first:before+3≤n)
    (boot:Start prog J.u (pack B X before) n) (sp:Small b (debit))
    (hdr:J.header=head₃) (hi:WordRAM.FieldCPU.Trie.floorSpace J≤X.ix (head₃+1))
    (buf:Buffer a.tab S sz₃ wg D₃ X) (width:sz₃≤64*wg*wg)
    (dir:Pane.Directory b n D₃ sz₃ X x.line A.name)
    (num:X.ix 1=sz₃)
    (scale:Seal.kept D₃ sz₃ J.u X)
    (model:WordField.Model x.line A.name top S) (fit:top≤sz₃)
    (en:Enabled a.tab sc J.u x) (step:Debit ac L y G bill)
    (ticks:bill.ticks=1)
    (co:Const H.env)
    (price₀:Virtual.StateOf H V M m t₀ w K L₀ R₀ (num₃)) (hit:atReg H.env .hit m)
    (s:Supply H.main J.N x send₀ end₀)
    (surface:Surface H.main J.N x A.name)
    (live:Chrono.Relay.Live H.main J.N x.line.desk.s)
    (mark:Chrono.Tint.Marker.Stored H.main x.line)
    (al:Atlas (Ordinary.lower b C (pack B X before)) D₃ J.N (grand J.u)):
    ∃XX TT YY j,Run C (FieldCPU.env C J.u weights) prog (FieldCPU.state C H (pack B X before))
      (.step (FieldCPU.state C YY (pack B XX (after+3)))) j ∧ j≤Seed.total a.tab wg sz₃+420 ∧
      Start prog J.u (pack B XX (after+3)) (debit) ∧
      XX.ix head₃=sz₃ ∧ WordRAM.FieldCPU.Trie.floorSpace J≤XX.ix (head₃+1) ∧
      Supply YY.main J.N x send₀ end₀ ∧
      Virtual.StateOf YY V M m t₀ w K L₀ R₀ (num₃) ∧ atReg YY.env .hit m ∧
      Surface YY.main J.N x A.name ∧ Pane.Directory b (debit) D₃ sz₃ XX x.line A.name ∧
      Atlas (Ordinary.lower b C (pack B XX (after+3))) D₃ J.N (grand J.u) ∧
      XX.ix (head₃+5)+sz₃=D₃ ∧ XX.ix 1=sz₃ ∧ Seal.kept D₃ sz₃ J.u XX ∧
      WordField.Model x.pre.line A.name top TT ∧
      Buffer a.tab TT sz₃ wg D₃ XX ∧
      Seed.Across sz₃ D₃ X XX ∧ Pocket.Protected H.main YY.main ∧ YY.aux=H.aux:=by
  obtain ⟨idle,off,_,_⟩:=cleared en step ticks
  have metadata:Meta H.main J.N x A.name:=by
    refine ⟨surface,live,mark,?_,s.blocks⟩
    obtain ⟨f,h,q⟩:=s.view
    intro i a
    have e:=(h i (s.room i a)).1
    rw [q _ a] at e
    exact e
  obtain ⟨XX,TT,YY,j,path,cost,start,buffer,endAt,d,v,m₀,kept,protect,aux,on,_,_⟩:=
    unlockedThin (job:=J) C weights loc atEnd place first boot sp hdr hi buf dir s.room fit width metadata
      model ac idle off co ⟨price₀.store.br,price₀.store.bw,hit⟩
  have inc:n≤debit:=by omega
  have large:Small b J.N:=al.room.down (by omega)
  have paid:=pricesAfter price₀ protect aux on
  refine ⟨XX,TT,YY,j,path,cost,start,buffer.live.dim,endAt,routed s ac protect v co.space large,
    paid,on.last,v.surface,widenDir d inc sp,atlasAfter al boot start (sp.down inc) sp kept,
    buffer.ptr.symm,(kept.fixed 1 (by decide)).trans num,?_,m₀,buffer,kept,protect,aux⟩
  exact ⟨(kept.bound (D₃+63*J.N) (by omega) (by omega)).trans scale.1,
      (kept.bound (D₃+63*J.N+1) (by omega) (by omega)).trans scale.2⟩

end WordAudit.Clock.Bind
#print axioms WordAudit.Clock.Bind.sweepThin
-- WordAuditBindShortDock.lean
namespace WordAudit.Clock.Bind
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6500
variable {b f pc n D N i j k:Nat} {s t u:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}


open WordRAM.Native.Low32
open WordBootAuxCPU (atPC)
open Lean.Grind ForestLine.Executable ParityCode
variable {h:Nat} {P:Type} [IntModule P] [LE P] [DecidableLE P] {r:Frontline F P}
  {U:File b} {δ α β:State b f} {name:Nat→Nat} 


open Agenda (shift)
open WordRAM.Native.Low32.Deck (Given Result Colors)
open Pane (address)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]



variable {m:Nat}

open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open WordClockMin (task)
open Agenda Agenda.Shelf
open RollCode (Tape)
open PortChart.Exit PortChart.Exit.RoundState.Rotor
variable {X:Tape F} {x:Sheet F P} {g:Nat}


open Agenda.Carousel
open WordRAM.FieldCPU
open WordRAM.Native.Alarm (ReadyClock)
open PortController (grand)
open ParityPrice
open Native.Virtual.Feed (Quoted rows)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter (Large.receipt)
open Native.Virtual (vector prices)
variable {V:Store} {M:Nat→Int} {K l t₀ w h₀:Nat} {L₀ R₀:Nat→Nat}
  {u₀:Input F P} {sc:Scalars P} {A:Virtual.Feed.Map} {mapping:Coord→Option Nat} {H₀:File b}
local notation "s₀" => Agenda.shift D N

open WordRAM.FieldCPU.Repair.Reseat (At)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter
variable {Y:File b} {limit:Nat}
local notation "num₀" => WordRAM.Native.Virtual.Feed.rows s₀ N
local notation "vv" => vector V L₀ R₀
local notation "mm" => prices M L₀ R₀


open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Grid)

open StencilPort (header)
variable {tab:TensorBlocks.Table}


open PortBill (physical)


open RollCode (pack)
open StencilStartup (directory)
open WordRAM.FieldCPU.Repair.Reseat (Dock seedHeap)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full (startAt)
open StencilRelink (Buffer)
open WordAudit.Clock.Cap (Engine)
variable {a:RollKernel.Recipe .rect (2*k) (4*k+1)}
 {B:Ctrl F P} {top p:Nat} {S:FiveStore.Store F}

open WordRelative WordOrbit
open WordRAM.FieldCPU.Repair.Reseat
open WordBootWiredImage (clockStart Tail)
open FieldCPU.Gauss (high arena)
variable {J:PortChart.Job F P} {weights:Ix b→Word b}
    {y:Sheet F P} {L G:PortLedger.Record} {bill:Bill} {ac:Ready sc J.u x}
    {send₀ end₀:Nat→Nat} {ex:Joined.Exits} {resume halt alt terminal done:Nat}
    {tail₀:Tail} {init extra back front:List Code}

local notation "sz₃" => physical (Input.n (PortChart.Job.u J))
local notation "D₃" => arena (RollKernel.Recipe.tab a) J
local notation "sh₃" => Agenda.shift D₃ sz₃
local notation "num₃" => WordRAM.Native.Virtual.Feed.rows sh₃ sz₃
local notation "head₃" => header (RollKernel.Recipe.tab a)


open Fine (schedule missFee)
open Native.Alarm (Ground)
open WordAudit (blockWidth blockCount)
open Repair.Reseat.SeedStage.Full (roomAt)


variable {before after:Nat}
local notation "wg" => FiveBound.width (Input.n (PortChart.Job.u J))

open Consult.Track.Flow (Flags)
open Consult.Track.Flow.Grow (Standing)
open Reentry (ReadyFile)
open Bias.Pay.Cycle (headCode Rooted)
open Consult.Cross (Weak)
open FieldCPU.Gift.Restore (highWidth highRows)
open Consult (Display)
open WordOrbit.Address (axes)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter.Large (fetchTag)
variable {Q:WordRAM.Native.Consult.Roster.Slots} {D₀:Nat→Nat}
  {pc₁ rise meet:Nat}
local notation "rh₄" => highRows (PortChart.Job.u J)
local notation "wh₄" => highWidth (PortChart.Job.u J)
local notation "finish₄" => Send.closedPc a (Send.probePc (RollKernel.Recipe.tab a) pc₁)

variable {K₁:Nat} {skip n₁:Nat} {r:WordAudit.Tick F P} {Z:File b} {cell:Tape F} {U:Store}
    {M₁:Nat→Int} {tx:FiveStore.Store F}
local notation "dc₄" => Consult.Track.Flow.Grow.digits (PortChart.Job.u J)

/-- Actual clock output on the pre-activation bank. No mask or answer is assumed in this packet. -/


structure ClockedThin (a:RollKernel.Recipe .rect (2*k) (4*k+1)) (C:Codec F f) (prog:List Code)
    (J:PortChart.Job F P) (sc:Scalars P) (x y:Sheet F P) (B:Ctrl F P)
    (name sender endpoint:Nat→Nat) (top m K n p:Nat)
    (V U:Store) (M M₁:Nat→Int) (S:FiveStore.Store F)
    (X:Tape F) (σ:State b f) (H:File b):Prop where
  pos:σ.pc.val=p
  boot:Start prog J.u (pack B X p) n
  lower:Ordinary.lower b C (pack B X p)=σ
  atlas:Atlas σ (arena a.tab J) J.N (grand J.u)
  cell:Buffer a.tab S J.N (FiveBound.width J.u.n) (arena a.tab J) X
  field:WordField.Model x.pre.line name top S
  dir:Pane.Directory b n (arena a.tab J) J.N X x.line name
  hdr:WordRAM.FieldCPU.Trie.floorSpace J≤X.ix ((header a.tab)+1)
  vault:Seal.kept (arena a.tab J) J.N J.u X
  small:top≤J.N
  surf:Surface H.main J.N x name
  bids:Supply H.main J.N x sender endpoint
  price:TripleTable H U M₁ (m+1) (highRows J.u) (highWidth J.u) K
  base:Origin.ReadyAt H (m+1)
  co:Const H.env
  source:get H.main .gram 13 0 1=m
  focus:Bias.Focused sc J.u y U M₁ (Consult.Track.Flow.Grow.digits J.u) (m+1) m
  live:Stitch.Resident sc (Ground J.u) U M₁ (Consult.Track.Flow.Grow.digits J.u) (m+1) m (WordClockMin.o y)
  old:∀l<m,U l=V l ∧ M₁ l=M l
  sel:Selected sc x.pre σ (-WordClockMin.o y)

theorem ClockedThin.dispatchAt (rdy:ClockedThin a C prog J sc x y B name send₀ end₀ top m K n pc V U M M₁ tx cell σ H)
    (pr:Debit ac L y G bill) (tick:bill.ticks=1) (iss:Issued J.u x bill L G r)
    (hdr:J.header=head₃) (site:At pc (fork skip) prog) (fit:pc+3≤n)
    (landing:skip≤n) (cap:Small b n):
    let Y:=noted σ H
    let val:=WordClockMin.o x.pre+ -WordClockMin.o y
    Y.main=H.main ∧ Y.aux=H.aux ∧
    TripleTable Y U M₁ (m+1) rh₄ wh₄ K ∧ Origin.ReadyAt Y (m+1) ∧ Const Y.env ∧
    ((index σ 31=0 ∧ bill.releases=0 ∧ r=bare x ∧ y=x.pre.shift val ∧
      Run C I prog ⟨σ,H⟩ (.step (FieldCPU.state C Y (pack B cell skip))) 9 ∧
      Start prog J.u (pack B cell skip) n ∧
      Atlas (Ordinary.lower b C (pack B cell skip)) D₃ sz₃ (grand J.u)) ∨
     (index σ 31=1 ∧ bill.releases=1 ∧ r.key=some (index σ 30,val) ∧
      Pairs.Realized sc J.u x (index σ 30) r ∧
      Run C I prog ⟨σ,H⟩ (.step ⟨carryKey σ (pc+3),Y⟩) 10 ∧
      Primed C B a.tab D₃ sz₃ J.u cell n (index σ 30) (carryKey σ (pc+3)) ∧
      (carryKey σ (pc+3)).pc.val=pc+3)):=by
  intro Y val
  obtain ⟨price,base,co⟩:=unspoiled σ rdy.price rdy.base rdy.co
  refine ⟨rfl,rfl,price,base,co,?_⟩
  rcases picked pr tick iss rdy.sel with ⟨bit,no,key,act⟩|⟨bit,yes,key,got⟩
  · left
    have p:=dispatch (C:=C) (I:=I) (H:=H) (site.lines (n:=3) rfl (cap.down fit)) rdy.pos
    rw [ite_eq_left bit] at p
    have e:atPC σ Y skip=FieldCPU.state C Y (pack B cell skip):=by rw [←rdy.lower];rfl
    rw [e] at p
    exact ⟨bit,no,key,act,p,⟨⟨landing,rdy.boot.moves.2⟩,rdy.boot.prog,rdy.boot.rows,
      rdy.boot.pairs,rdy.boot.columns⟩,rdy.atlas.keep (by intro i _ _;rw [←rdy.lower];rfl)⟩
  right
  have bound:=WordRAM.FieldCPU.Trie.overlay J hdr
  have low:=StencilQuiet.low a.tab
  have hi:=rdy.hdr
  have addr:D₃=head₃+8+3*sz₃:=rfl
  have pos:128≤sz₃:=(WordAudit.Foreign.Weave.scale_ok J).1
  change D₃+96*sz₃≤WordRAM.FieldCPU.Trie.floorSpace J at bound
  exact ⟨bit,yes,key,got,riseKey site rdy.pos fit rdy.boot cap rdy.lower rdy.vault
    (by omega) low (by omega) (by omega) bit⟩


end WordAudit.Clock.Bind
namespace WordAudit.Clock.Bind
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6500
variable {b f pc n D N i j k:Nat} {s t u:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}


open WordRAM.Native.Low32
open WordBootAuxCPU (atPC)
open Lean.Grind ForestLine.Executable ParityCode
variable {h:Nat} {P:Type} [IntModule P] [LE P] [DecidableLE P] {r:Frontline F P}
  {U:File b} {δ α β:State b f} {name:Nat→Nat} 


open Agenda (shift)
open WordRAM.Native.Low32.Deck (Given Result Colors)
open Pane (address)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]



variable {m:Nat}

open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open WordClockMin (task)
open Agenda Agenda.Shelf
open RollCode (Tape)
open PortChart.Exit PortChart.Exit.RoundState.Rotor
variable {X:Tape F} {x:Sheet F P} {g:Nat}


open Agenda.Carousel
open WordRAM.FieldCPU
open WordRAM.Native.Alarm (ReadyClock)
open PortController (grand)
open ParityPrice
open Native.Virtual.Feed (Quoted rows)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter (Large.receipt)
open Native.Virtual (vector prices)
variable {V:Store} {M:Nat→Int} {K l t₀ w h₀:Nat} {L₀ R₀:Nat→Nat}
  {u₀:Input F P} {sc:Scalars P} {A:Virtual.Feed.Map}  {H₀:File b}
local notation "s₀" => Agenda.shift D N

open WordRAM.FieldCPU.Repair.Reseat (At)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter
variable {Y:File b} {limit:Nat}
local notation "num₀" => WordRAM.Native.Virtual.Feed.rows s₀ N
local notation "vv" => vector V L₀ R₀
local notation "mm" => prices M L₀ R₀


open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Grid)

open StencilPort (header)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (imageAt backPc)
variable {tab:TensorBlocks.Table}


open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Continued wiredKey)
open PortBill (physical)


open RollCode (pack)
open StencilStartup (directory)
open WordRAM.FieldCPU.Repair.Reseat (Dock seedHeap)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full (startAt)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (berth)
open StencilRelink (Buffer)
open WordAudit.Clock.Cap (Engine)
variable {a:RollKernel.Recipe .rect (2*k) (4*k+1)}
 {B:Ctrl F P} {top p:Nat} {S:FiveStore.Store F}

open WordRelative WordOrbit
open WordRAM.FieldCPU.Repair.Reseat
open WordBootWiredImage (clockStart Tail)
open FieldCPU.Gauss (high arena)
variable {J:PortChart.Job F P} {weights:Ix b→Word b}
    {y:Sheet F P} {L G:PortLedger.Record} {bill:Bill} {ac:Ready sc J.u x}
    {send₀ end₀:Nat→Nat} {ex:Joined.Exits} {resume halt alt terminal done:Nat}
    {tail₀:Tail} {init extra back front:List Code}

local notation "sz₃" => physical (Input.n (PortChart.Job.u J))
local notation "D₃" => arena (RollKernel.Recipe.tab a) J
local notation "sh₃" => Agenda.shift D₃ sz₃
local notation "num₃" => WordRAM.Native.Virtual.Feed.rows sh₃ sz₃
local notation "head₃" => header (RollKernel.Recipe.tab a)


open Fine (schedule missFee)
open Native.Alarm (Ground)
open WordAudit (blockWidth blockCount)
open Repair.Reseat.SeedStage.Full (roomAt)

open WordAudit.Sweep WordAudit.Sweep.Pocket WordAudit.Sweep.Seed
variable {before after:Nat}
local notation "wg" => FiveBound.width (Input.n (PortChart.Job.u J))
local notation "debit" => n+Seed.work sz₃+x.line.width*StencilShearOne.fee (RollKernel.Recipe.tab a) wg



theorem clockThin
    (firstPc:before=(clockStart a ex resume halt init).length)
    (prev:front=clockStart a ex resume halt (Seed.withSweep a ex resume halt init))
    (entry:pc=Large.start a.tab front+33)
    (place:terminal=pc+(mountedAt a.tab pc).length) (dst:done=returnPc a (terminal+9)+2)
    (program:prog=Campus.mounted a ex resume halt alt tail₀ (Seed.withSweep a ex resume halt init) (mountedAt a.tab pc)
      (Origin.upgrade++(Campus.exit a done++extra)) back)
    (track:Tracked J.u x L)
    (act:Accounts sc J.u x (vv) (mm) (Consult.Track.Flow.Grow.digits J.u) num₃ send₀ end₀)
    (book:Quoted sc J.u x A H₀ (Consult.Track.Flow.Grow.digits J.u) m t₀ w K sh₃ sz₃ V M L₀ R₀)
    (boot:Start prog J.u (pack B X before) n)
    (hdr:J.header=head₃) (hi:WordRAM.FieldCPU.Trie.floorSpace J≤X.ix (head₃+1))
    (buf:Buffer a.tab S sz₃ wg D₃ X)
    (dir:Pane.Directory b n D₃ sz₃ X x.line A.name)
    (num:X.ix 1=sz₃)
    (scale:Seal.kept D₃ sz₃ J.u X)
    (model:WordField.Model x.line A.name top S) (fit:top≤sz₃)
    (en:Enabled a.tab sc J.u x) (step:Debit ac L y G bill)
    (ticks:bill.ticks=1)
    (co:Const H.env)
    (price₀:Virtual.StateOf H V M m t₀ w K L₀ R₀ (num₃)) (hit:atReg H.env .hit m)
    (s:Supply H.main J.N x send₀ end₀)
    (surface:Surface H.main J.N x A.name)
    (live:Chrono.Relay.Live H.main J.N x.line.desk.s)
    (mark:Chrono.Tint.Marker.Stored H.main x.line)
    (al:Atlas (Ordinary.lower b C (pack B X before)) D₃ J.N (grand J.u))
    {W₀:Nat} (input:WordSize.Axis.Integers sc J.u W₀)
    (main:WordSize.maxPrice J.u W₀≤K) (advance:ac.step=some y)
    (space:Linear.RoomFor b 4 1 K w 1 1)
    (rDim:t₀=FieldCPU.Gift.Restore.highRows J.u) (priceFit:m≤sh₃) (blk:w=blockWidth (grand J.u))
    (room:Small b ((debit)+headroom a J.u t₀ w)):
    ∃TT j₀ h Z V' M' τ Y YY,
      Run C (FieldCPU.env C J.u weights) prog (FieldCPU.state C H (pack B X before)) (.step ⟨τ,Z⟩) (j₀+h) ∧
      j₀≤Seed.total a.tab wg sz₃+420 ∧
      FiveStore.width TT=FiveStore.width S ∧
      ClockedThin a C prog J sc x y B A.name send₀ end₀ top m K (debit+headroom a J.u t₀ w)
        (done+16+35+551) V V' M M' TT Y τ Z ∧
      Pocket.Protected H.main YY ∧
      (∀p i j,Small b p→Small b i→Small b j→notClock p i j→
        get Z.main .gram p i j=get YY .gram p i j) ∧
      At (done+16+35+551) extra prog ∧
      h+clockBank a J.u (missFee J.u t₀ w) y ≤
        clockBank a J.u (missFee J.u t₀ w) x+service a J.u t₀ w:=by
  have sp:Small b (debit):=room.down (Nat.le_add_right _ _)
  obtain ⟨loc,next,atEnd,place₀,first⟩:=Seed.mountedSection firstPc prev entry place dst program
    boot.prog (sp.down (show n≤debit by omega))
  have width:sz₃≤64*wg*wg:=(FieldCPU.span J.u.n).2
  obtain ⟨XX,TT,YY,j₀,run,cost,start,dim,endAt,supply,state',hit',surf,d,atlas,ptr,num',seal',field,buf',frame,protect,aux⟩:=
    sweepThin C weights loc atEnd place₀ first boot sp hdr hi buf width dir num scale model fit en step ticks co price₀ hit s surface live mark al
  rw [←next] at start atlas run
  have lim:∀i∈WordOrbit.Address.axes x,A.name i<J.N:=fun i hi=>Nat.lt_of_lt_of_le (model.lt i hi) fit
  obtain ⟨h,Z,V',M',τ,Y,path,proof⟩:=
    calendarThin (C:=C) (weights:=weights) prev entry place dst program start hdr dim endAt supply en step ticks track act
      book state' hit' surf d lim atlas ptr num' seal' field fit buf' input main advance space priceFit blk room
  obtain ⟨table,base,cst,gr,last,focus,res,old,pos,ending,boot',lower,seen,sel,_,extraAt,same,price⟩:=proof
  obtain ⟨_,hi',_,_,_,sealY,surfaceY,supplyY,dirY,_,_⟩:=
    afterClock J.legal ac track rfl rfl fit field lim d seal' endAt surf supply gr ending lower same room
      (Nat.le_add_right _ _) X before
  have len:FiveStore.width TT=FiveStore.width S:=
    buf'.live.count.symm.trans ((frame.fixed 9 (by decide)).trans buf.live.count)
  rw [pos] at boot' lower
  rw [rDim,blk] at table
  exact ⟨TT,j₀,h,Z,V',M',τ,Y,YY.main,run.append path,cost,len,
    ⟨pos,boot',lower,seen,ending,field,dirY,hi',sealY,fit,surfaceY,supplyY,table,base,cst,
      last,focus,res,old,sel⟩,protect,gr,extraAt,price⟩

end WordAudit.Clock.Bind
namespace WordAudit.Clock.Bind
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6500
variable {b f pc n D N i j k:Nat} {s t u:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}


open WordRAM.Native.Low32
open WordBootAuxCPU (atPC)
open Lean.Grind ForestLine.Executable ParityCode
variable {h:Nat} {P:Type} [IntModule P] [LE P] [DecidableLE P] {r:Frontline F P}
  {U:File b} {δ α β:State b f} {name:Nat→Nat} 


open Agenda (shift)
open WordRAM.Native.Low32.Deck (Given Result Colors)
open Pane (address)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]



variable {m:Nat}

open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open WordClockMin (task)
open Agenda Agenda.Shelf
open RollCode (Tape)
open PortChart.Exit PortChart.Exit.RoundState.Rotor
variable {X:Tape F} {x:Sheet F P} {g:Nat}


open Agenda.Carousel
open WordRAM.FieldCPU
open WordRAM.Native.Alarm (ReadyClock)
open PortController (grand)
open ParityPrice
open Native.Virtual.Feed (Quoted rows)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter (Large.receipt)
open Native.Virtual (vector prices)
variable {V:Store} {M:Nat→Int} {K l t₀ w h₀:Nat} {L₀ R₀:Nat→Nat}
  {u₀:Input F P} {sc:Scalars P} {A:Virtual.Feed.Map} {mapping:Coord→Option Nat} {H₀:File b}
local notation "s₀" => Agenda.shift D N

open WordRAM.FieldCPU.Repair.Reseat (At)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter
variable {Y:File b} {limit:Nat}
local notation "num₀" => WordRAM.Native.Virtual.Feed.rows s₀ N
local notation "vv" => vector V L₀ R₀
local notation "mm" => prices M L₀ R₀


open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Grid)

open StencilPort (header)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (imageAt backPc)
variable {tab:TensorBlocks.Table}


open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Continued wiredKey)
open PortBill (physical)


open RollCode (pack)
open StencilStartup (directory)
open WordRAM.FieldCPU.Repair.Reseat (Dock seedHeap)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full (startAt)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (berth)
open StencilRelink (Buffer)
open WordAudit.Clock.Cap (Engine)
variable {a:RollKernel.Recipe .rect (2*k) (4*k+1)}
 {B:Ctrl F P} {top p:Nat} {S:FiveStore.Store F}

open WordRelative WordOrbit
open WordRAM.FieldCPU.Repair.Reseat
open WordBootWiredImage (clockStart Tail)
open FieldCPU.Gauss (high arena)
variable {J:PortChart.Job F P} {weights:Ix b→Word b}
    {y:Sheet F P} {L G:PortLedger.Record} {bill:Bill} {ac:Ready sc J.u x}
    {send₀ end₀:Nat→Nat} {ex:Joined.Exits} {resume halt alt terminal done:Nat}
    {tail₀:Tail} {init extra back front:List Code}

local notation "sz₃" => physical (Input.n (PortChart.Job.u J))
local notation "D₃" => arena (RollKernel.Recipe.tab a) J
local notation "sh₃" => Agenda.shift D₃ sz₃
local notation "num₃" => WordRAM.Native.Virtual.Feed.rows sh₃ sz₃
local notation "head₃" => header (RollKernel.Recipe.tab a)


open Fine (schedule missFee)
open Native.Alarm (Ground)
open WordAudit (blockWidth blockCount)
open Repair.Reseat.SeedStage.Full (roomAt)

open WordAudit.Sweep WordAudit.Sweep.Pocket WordAudit.Sweep.Seed
variable {before after:Nat}
local notation "wg" => FiveBound.width (Input.n (PortChart.Job.u J))

open Consult.Track.Flow (Flags)
open Consult.Track.Flow.Grow (Standing)
open Reentry (ReadyFile)
open Bias.Pay.Cycle (headCode Rooted)
open Consult.Cross (Weak)
open FieldCPU.Gift.Restore (highWidth highRows)
open Consult (Display)
open WordOrbit.Address (axes)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter.Large (fetchTag)
variable {Q:WordRAM.Native.Consult.Roster.Slots} {D₀:Nat→Nat}
  {pc₁ rise meet:Nat}
local notation "rh₄" => highRows (PortChart.Job.u J)
local notation "wh₄" => highWidth (PortChart.Job.u J)
local notation "finish₄" => Send.closedPc a (Send.probePc (RollKernel.Recipe.tab a) pc₁)
variable {r:WordAudit.Tick F P}
local notation "debit" => n+Seed.work sz₃+x.line.width*StencilShearOne.fee (RollKernel.Recipe.tab a) wg



theorem dockThin {d q dest:Nat}
    (firstPc:before=(clockStart a ex resume halt init).length)
    (prev:front=clockStart a ex resume halt (Seed.withSweep a ex resume halt init))
    (entry:pc=Large.start a.tab front+33)
    (place:terminal=pc+(mountedAt a.tab pc).length) (dst:done=returnPc a (terminal+9)+2)
    (spot:pc₁=done+16+35+551+extra.length)
    (program:prog=Send.assembledClock a d ex resume halt alt q dest rise before
      (Seed.withSweep a ex resume halt init) (mountedAt a.tab pc)
      (Origin.upgrade++(Campus.exit a done++extra)) back)
    (track:Tracked J.u x L) (advance:ac.step=some y) (paid:Debit ac L y G bill)
    (issue:Issued J.u x bill L G r)
    (atDock:Send.Dock C prog a.tab J.u sc x B X (finish₄+3) H name S Q V M D₀ L₀ R₀ n top m K)
    (hdr:J.header=head₃) (hi:WordRAM.FieldCPU.Trie.floorSpace J≤X.ix (head₃+1))
    (lo:m≤sh₃)
    (cap:Small b (n+reserveDispatch a J.u))
    (neg:x.line.desk.meet=none) (none:x.line.desk.discover=none)
    (quiet:Send.Quiet a.tab sc J.u x name H H₀ A V M L₀ R₀ m K)
    {W₀:Nat} (input:WordSize.Axis.Integers sc J.u W₀)
    (main:WordSize.maxPrice J.u W₀≤K)
    (space:Linear.RoomFor b 4 1 K wh₄ 1 1)
    (weights:Ix b→Word b):
    bill.ticks=1 ∧ (∃TT j₀ h Z V' M' τ Y YY,
      Run C (FieldCPU.env C J.u weights) prog (FieldCPU.state C H (pack B X (finish₄+3))) (.step ⟨τ,Z⟩) (1+(j₀+h)) ∧
      j₀≤Seed.total a.tab wg sz₃+420 ∧
      FiveStore.width TT=FiveStore.width S ∧
      ClockedThin a C prog J sc x y B name (Large.fetchTag H.main 1) (Large.fetchTag H.main 0) top m K
        (debit+headroom a J.u rh₄ wh₄) (done+16+35+551) V V' M M' TT Y τ Z ∧
      Pocket.Protected H.main YY ∧
      (∀p i j,Small b p→Small b i→Small b j→notClock p i j→
        get Z.main .gram p i j=get YY .gram p i j) ∧
      At (done+16+35+551) (extra++Send.block a pc₁ rise before) prog ∧
      h+clockBank a J.u (missFee J.u rh₄ wh₄) y ≤
        clockBank a J.u (missFee J.u rh₄ wh₄) x+service a J.u rh₄ wh₄):=by
  have ticks:bill.ticks=1:=by
    have zero:x.line.next=Option.none:=by simp [Frontline.next,neg,none]
    cases paid.event with
    | edit h _=>rw [zero] at h;contradiction
    | join h _ _ _=>rw [neg] at h;contradiction
    | rise _ h=>rw [none] at h;contradiction
    | pulse | release=>rfl
  refine ⟨ticks,?_⟩
  let init₁:=Seed.withSweep a ex resume halt init
  let middle:=mountedAt a.tab pc
  let through:=Origin.upgrade++(Campus.exit a done++extra)
  have pos₀:pc=Large.start a.tab (clockStart a ex resume halt init₁)+33:=by rw [entry,prev]
  obtain ⟨sp,body₀⟩:=Send.calendarPos d q dest rise before alt extra back pos₀ place dst
  obtain ⟨_,_,_,branch,_⟩:=Send.onClock a d ex resume halt alt q dest rise before init₁ middle through back
  have pos₁:(Send.campusFront a ex resume halt alt init₁ middle through).length=pc₁:=sp.trans spot.symm
  have body:prog=Campus.mounted a ex resume halt alt (Send.goTail a d q dest) init₁ middle
      (Origin.upgrade++(Campus.exit a done++(extra++Send.block a pc₁ rise before))) back:=by
    rw [←pos₁]; exact program.trans body₀
  rw [←program,pos₁] at branch
  have sn:Small b n:=cap.down (Nat.le_add_right _ _)
  have landing:before≤n:=by
    have ob:=Seed.mountedSection firstPc prev entry place dst body atDock.start.prog sn
    exact Nat.le_trans (Nat.le_add_right _ 3) ob.2.2.2.2
  have fit:finish₄+3+1≤n:=by
    obtain ⟨l,z,e,t⟩:=branch
    have ft:=atDock.fits
    rw [t,List.length_append,List.length_append] at ft
    simp only [List.length_cons,List.length_nil] at ft
    change finish₄+3=l.length at e
    omega
  have boot:Start prog J.u (pack B X before) n:=
    ⟨⟨landing,atDock.start.moves.2⟩,atDock.start.prog,atDock.start.rows,atDock.start.pairs,atDock.start.columns⟩
  have jump:Run C (FieldCPU.env C J.u weights) prog (FieldCPU.state C H (pack B X (finish₄+3)))
      (.step (FieldCPU.state C H (pack B X before))) 1:=
    .one (WordBootAuxCPU.jumpAt (σ:=Ordinary.lower b C (pack B X (finish₄+3))) (H:=H)
      (dest:=before) (sn.down (show finish₄+3≤n by omega))
      ((branch.lines (n:=1) rfl (sn.down fit)).line 0 (show 0<1 by decide)))
  have atlas:Atlas (Ordinary.lower b C (pack B X before)) D₃ J.N (grand J.u):=
    atDock.atlas.keep (fun _ _ _=>rfl)
  have model:WordField.Model x.line A.name top S:=by rw [quiet.names];exact atDock.res.post.model
  have d:Pane.Directory b n D₃ sz₃ X x.line A.name:=by rw [quiet.names];exact atDock.res.post.dir
  have len:x.line.width≤sz₃:=by
    obtain ⟨_,active⟩:=track
    have l:x.line.width≤6*grand J.u:=(ac.state.bounded active).2
    have a:32*grand J.u≤sz₃:=atDock.atlas.small
    omega
  have room:Small b (debit+headroom a J.u rh₄ wh₄):=by
    have e:=Nat.mul_le_mul_right (StencilShearOne.fee a.tab wg) len
    unfold reserveDispatch at cap
    exact cap.down (by omega)
  obtain ⟨T,j,h,Z,V',M',τ,Y,YY,path,fee,wid,post,keep,tags,site,credit⟩:=
    clockThin (C:=C) (weights:=weights) firstPc prev entry place dst body track quiet.accounts quiet.quote
      boot hdr hi atDock.buf d atDock.buf.live.factors.dim atDock.res.post.archive model atDock.res.post.small
      atDock.res.post.en paid ticks quiet.constants quiet.state quiet.head quiet.supply quiet.surf
      atDock.res.post.live atDock.res.mark atlas input main advance space rfl lo rfl room
  rw [quiet.names] at post
  exact ⟨T,j,h,Z,V',M',τ,Y,YY,jump.append path,fee,wid,post,keep,tags,site,credit⟩

end WordAudit.Clock.Bind
#print axioms WordAudit.Clock.Bind.dockThin
