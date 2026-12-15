import WordReleaseFeed
import WordReleaseJoin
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

open Chrono.Relay (Panel Live)
open Chrono.Relay.Wing (Enrolled commitDone splitDone)
open Salary.Roster.Journal (Placed)
open WordRAM.FieldCPU.ContactSeed.CopyMap (History)
open ParityUnits
variable {Y J:File b} {birth:Birth F P} {paid:Bool}

structure Resumed (H Y:File b) (N:Nat) (x y:Sheet F P) (k R L:Nat) (g:Birth F P) (paid:Bool):Prop where
  decor:Chrono.Relay.Grant.Decorated Y.main N y
  aside:Chrono.Relay.Aside H.main Y.main
  gate:Wired H.main g.desk.s → Wired Y.main y.line.desk.s
  const:Const Y.env
  len:atReg Y.env .terms N
  cell:atReg Y.env .ti (if paid then Chrono.slot x.book (some k) else 0 : Nat)
  bl:atReg Y.env .blocks R
  wi:atReg Y.env .width L
  digit:Y.main .digit=H.main .digit
  auxDigit:Y.aux .digit=H.aux .digit
  auxGram:Y.aux .gram=H.aux .gram
  rest:∀p,Small b p → p≠2 → p≠5 → p≠7 → p≠8 → p≠14 → ∀j k,get Y.main .gram p j k=get H.main .gram p j k

theorem resumedKept (stamp:Enrolled J Y N x y k R L birth paid) (gr:J.main .gram=H.main .gram)
    (dg:J.main .digit=H.main .digit) (ag:J.aux .gram=H.aux .gram) (ad:J.aux .digit=H.aux .digit):
    Resumed H Y N x y k R L birth paid:=by
  refine ⟨stamp.decor,?_,?_,stamp.const,stamp.len,stamp.cell,stamp.bl,stamp.wi,
    (stamp.other _ (by decide)).trans dg,by rw [stamp.aux,ad],by rw [stamp.aux,ag],?_⟩
  · intro j l m i;rw [stamp.aside _ l m];unfold WordRAM.get;rw [gr]
  · intro w;apply stamp.gate
    intro i mi;unfold Chrono.Tint.Entry.view WordRAM.get;rw [gr];exact w i mi
  intro p sp a c d e f j k
  rw [stamp.rest _ sp a c d e f]
  unfold WordRAM.get;rw [gr]

theorem resumedTable (stamp:Enrolled J Y N x y k R L birth paid) (tb:TripleTable J V M m R L K):
    TripleTable Y V M m R L K:=by
  refine ⟨stamp.bl,stamp.wi,by rw [stamp.aux];exact tb.aux,?_,tb.norm,tb.size⟩
  intro i mi;unfold WordRAM.get;rw [stamp.other _ (by decide)];exact tb.main i mi

def splitDoneFront (front:List Native.Code) (t:Table):List Native.Code:=
  beforeBranch front t++branch (rawExit front t + 21 + 8)
def finishDoneCode (front tail:List Native.Code) (t:Table):List Native.Code:=
  splitDoneFront front t++Chrono.Relay.Wing.commitDone (rawExit front t + 21)++tail

theorem splitDoneLength (front:List Native.Code) (t:Table):
    (splitDoneFront front t).length=rawExit front t+21:=by
  rw [splitDoneFront,List.length_append,beforeLength]
  rfl

theorem finishDonePlace (front tail:List Native.Code) (t:Table):
    finishDoneCode front tail t=latched front (Chrono.Relay.Wing.commitDone (rawExit front t+21)++tail) t (rawExit front t+21+8):=by
  simp only [finishDoneCode,splitDoneFront,latched,List.append_assoc]

local notation "a₀" => x.pre.stamp
local notation "s₀" => x.pre.log
local notation "entryPC" => rawExit front t
local notation "whole" => finishDoneCode front back t

/-- The old physical matrix and the three price rows decide the path. Both
paths rejoin at the next PC; all table reads are charged before the join. -/
theorem finishDone (r:Realized sc u x k tx) (en:Enabled t sc u x)
    (step:Debit ac de y ed bill) (ticks:bill.ticks=1)
    (tr:Tracked u x de) (src:ac.step=some y)
    (event:RoundState.Trigger r.pre.state δ)
    (old:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket)
    (book:y.book=ticket.result.book) (line:y.line=ticket.result.front)
    (model:WordField.Model X₀ name top S)
    (ins:Inputs (tape ctrl) X₀ x.book k name)
    (face:pick (ctrl.index 21) G₀ J₀=wayPoint r δ)
    (st:Began H.env nn P₀ (wayPoint r δ).2 a₀ R L) (lost:atReg H.env .old k)
    (live:∀i∈axes x.pre,i<nn) (slots:Priced sc u x H.main V M dec m arg)
    (tabs:Nest.Tabs H.main nn x.book) (sm:Small b (m+1))
    (table:TripleTable H V M (m+1) R L K)
    (ord:(WordRAM.order R L).filterMap dec=(Ground u).reverse)
    (ok:∀ c n,dec c=some n → n∈Ground u)
    (focus:Bias.Focused sc u y V M dec (m+1) m)
    (timed:x.pre.time sc=some (o x.pre-o y))
    (max:Small b (3*K)) (room:Room b 3 1 16 L)
    (buffer:Buffer t S nn W D (tape ctrl)) (cap:nn≤64*W*W) (high:top≤nn)
    (sp:Small b (nn+2)) (roster:Placed H.main x)
    (base:Panel H.main nn u x.book (some k) (plan r δ))
    (side:get H.main .gram 8 14 P₀=if P₀∈(plan r δ).desk.shelf.rows then 0 else 1)
    (pre:Start whole u (jump ctrl front.length) n)
    (fit:entryPC+21+28≤n) (space:Small b (n+hitPrice t W)):
    ∃(Y:File b) (u':Ctrl F P) (fee:Nat),Native.Run C (env C u weights) whole
      (state C H (jump ctrl front.length))
      (.step (state C Y (jump u' (entryPC+21+28)))) fee ∧
      fee≤hitPrice t W+1544+233*R+60*L+1003*nn+409*y.book.cs.length ∧
      Preserve (tape ctrl) (tape u') ∧ Buffer t S nn W D (tape u') ∧
      Start whole u (jump u' (entryPC+21+28)) (n+hitPrice t W) ∧
      TripleTable Y V M (m+1) R L K ∧
      Resumed H Y nn x y k R L (plan r δ) ticket.result.spent:=by
  obtain ⟨hot,cold,_,U₀,valid,tree⟩:=planned r event old live book
  rw [finishDonePlace] at pre
  obtain ⟨J,u',a,run,cost,keep,buf,done,tb,hold,gr,dg,ag,ad⟩:=
    triggerAt (C:=C) (weights:=weights) r en step ticks rfl event old model ins face st lost
      live slots tabs sm table ord ok focus timed max room buffer cap high pre (by omega) space
  rw [←finishDonePlace] at run done
  obtain ⟨roster',base'⟩:=stampKept gr roster base
  have side':get J.main .gram 8 14 P₀=if P₀∈(plan r δ).desk.shelf.rows then 0 else 1:=by
    unfold WordRAM.get;rw [gr];exact side
  have bound:a₀≤nn:=WordOrbit.Packed.spare live
  have tip:Small b (a₀+2):=sp.down (by omega)
  have full:Small b ((splitDoneFront front t).length+27):=space.down (by rw [splitDoneLength];omega)
  let τ:=lower b C (jump u' entryPC)
  obtain ⟨Y,c,route,le,stamp⟩:=splitDone (codec:=C) (I:=env C u weights) (σ:=τ) (g:=plan r δ)
    (splitDoneFront front t) back ticket.result.spent full step tr en.legal en.reached (en.move src).reached
    roster' hot cold (sp.down (by omega)) hold tb.br tb.bw (planFold r U₀ valid tree) (resultDesk r old line) rfl side' tip valid tree base'
  rw [splitDoneLength] at route
  have finish:Start whole u (jump u' (entryPC+21+28)) (n+hitPrice t W):=
    ⟨⟨by change entryPC+21+28≤_;omega,done.moves.2⟩,done.prog,done.rows,done.pairs,done.columns⟩
  exact ⟨Y,u',_,run.append route,by omega,keep,buf,finish,resumedTable stamp tb,
    resumedKept stamp gr dg ag ad⟩

#print axioms finishDone


open Chrono.Tint.Photo (Taken)
open Bias.Pay (Current Pool)
open Bias.Pay.Cycle (ArchiveFrame Rooted)
open WordRAM.Native.Centers (Intact)
theorem Resumed.archive (out:Resumed H Y N x y k R L birth paid) (sz:Small b 66):ArchiveFrame H Y:=
  fun j _ i=>out.rest 13 (sz.down (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) i j

theorem Resumed.root (out:Resumed H Y N x y k R L birth paid) (sz:Small b 66)
    (first:Rooted t sc u x V M m J) (d:ReadFrame J H) (old:Intact V M m V' M'):
    Rooted t sc u x V' M' (m+1) Y:=
  first.move ((d.archive sz).trans (out.archive sz)) old (Nat.le_succ m)

theorem Resumed.prices (out:Resumed H Y N x y k R L birth paid) (sz:Small b 66)
    (c:Continuation sc u x H.main N V M dec m arg):
    Continuation sc u x Y.main N V M dec m arg:=by
  have p:=out.rest 13 (sz.down (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g:=out.rest 28 (sz.down (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a:=c.photo
  exact ⟨c.read.transfer p,c.sender,fun i m=>(p _ _).trans (c.sig _ m),
    ⟨⟨fun i m=>(g _ _).trans (a.plus _ m),fun i m=>(g _ _).trans (a.idle _ m),
      fun i m=>(g _ _).trans (a.mark _ m),fun i m _ u v=>(g _ _).trans (a.prev i m _ u v)⟩,
      fun i m=>(g _ _).trans (a.present _ m)⟩⟩


theorem Resumed.toPool (out:Resumed H Y N x y k R L birth paid)
    (c:Continuation sc u x H.main N V M dec m arg)
    (idle:∀i∈axes y,get Y.main .gram 8 16 i=Ingest.bit (decide (role y i=.idle)))
    (focus:Bias.Focused sc u y V M dec (m+1) m):
    Pool Y sc u x y V M dec (m+1) N m arg.full:=
  (out.prices out.const.space c).toPool
    ⟨out.decor.present,out.decor.rows,out.decor.marks,idle⟩ out.decor.live focus
#print axioms Resumed.root
#print axioms Resumed.toPool
end WordAudit.Schur
