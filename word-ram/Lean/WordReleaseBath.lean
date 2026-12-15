import WordReleaseDone
import WordReleaseForest
import WordReleaseDye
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

open Chrono.Relay.Dye (Guard)
open Chrono.Tint.Photo (Taken)
open Bias.Pay (Current Pool)
open Bias.Pay.Cycle (ArchiveFrame Rooted)
open WordRAM.Native.Centers (Intact)
open PortController (grand)
open Ingest (bit dir)
local notation "a₀" => x.pre.stamp
local notation "s₀" => x.pre.log

namespace Dormant

theorem lifted (s:Small b 66) (p:Guard h prior) (d:PaintData h u x k N):
    PaintData prior u x k N:=by
  have a:=p.gr 8 (s.down (by decide)) 26 (s.down (by decide)) (by decide)
  exact ⟨⟨(a _).trans d.stash.off,(a _).trans d.stash.size,(a _).trans d.stash.rem⟩,
    fun i mi=>(p.gr 8 (s.down (by decide)) 22 (s.down (by decide)) (by decide) _).trans (d.axis _ mi),
    fun i mi=>(p.all (s.down (by decide)) (by decide) _ _).trans (d.prior _ mi),
    fun i mi=>(p.all (s.down (by decide)) (by decide) _ _).trans (d.mask _ mi),
    fun j mj i mi=>(p.all (s.down (by decide)) (by decide) _ _).trans (d.book _ mj _ mi)⟩

theorem panel (s:Small b 66) (p:Guard h prior) (a:Panel h N u x.book (some k) birth)
    (r:tracks prior 0 N (Chrono.block birth)) (v:Live prior N birth.desk.s):
    Panel prior N u x.book (some k) birth:=by
  have e:=p.all (s.down (show 2≤66 by decide)) (by decide)
  have e':=p.all (s.down (show 7≤66 by decide)) (by decide)
  exact ⟨r,v,⟨fun i m=>(e _ _).trans (a.idx.first _ m),fun i m=>(e _ _).trans (a.idx.last _ m),
    fun j m i mi=>(e' _ _).trans (a.idx.bits _ m _ mi)⟩,⟨fun i mi=>(e _ _).trans (a.his.left _ mi),
    fun i mi=>(e _ _).trans (a.his.right _ mi),a.his.bound⟩,
    fun i mi=>(p.gr 8 (s.down (by decide)) 3 (s.down (by decide)) (by decide) _).trans (a.present _ mi)⟩

theorem placed (s:Small b 66) (p:Guard h prior) (a:Placed h x):Placed prior x:=by
  have e:=p.all (s.down (show 14≤66 by decide)) (by decide)
  exact ⟨fun i m=>(e _ _).trans (a.left _ m),fun i m=>(e _ _).trans (a.right _ m),
    fun i m=>(e _ _).trans (a.keys _ m),(p.all (s.down (by decide)) (by decide) _ _).trans a.count⟩

theorem prices (s:Small b 66) (p:Guard h prior) (c:Continuation sc u x h N V M dec m arg):
    Continuation sc u x prior N V M dec m arg:=by
  have e:=p.all (s.down (show 13≤66 by decide)) (by decide)
  have e':=p.all (s.down (show 28≤66 by decide)) (by decide)
  have a:=c.photo
  exact ⟨c.read.transfer e,c.sender,fun i m=>(e _ _).trans (c.sig _ m),
    ⟨⟨fun i m=>(e' _ _).trans (a.plus _ m),fun i m=>(e' _ _).trans (a.idle _ m),
      fun i m=>(e' _ _).trans (a.mark _ m),fun i m _ u v=>(e' _ _).trans (a.prev i m _ u v)⟩,
      fun i m=>(e' _ _).trans (a.present _ m)⟩⟩

theorem wire (s:Small b 66) (p:Guard h prior) (a:Wired h birth.desk.s):Wired prior birth.desk.s:=by
  intro i mi
  unfold Chrono.Tint.Entry.view
  rw [p.gr 8 (s.down (by decide)) 19 (s.down (by decide)) (by decide)]
  exact a i mi

theorem data (r:Realized sc u x k tx) (en:Enabled t sc u x)
    (step:Debit ac de y ed bill) (ticks:bill.ticks=1)
    (c:Continuation sc u x h N V M dec m arg) (tabs:Nest.Tabs h N x.book)
    (axis:Nest.Axis h N (Nest.shield x.book k x.book.cs))
    (hidden:Build.Hidden h N (s₀).offset (grand u) k)
    (routes:Routes h x N):PaintData h u x k N:=by
  obtain ⟨_,_,trail,_⟩:=Clock.Bind.cleared en step ticks
  refine ⟨hidden,axis,?_,tabs.all.bits _ r.sites.mem,routes⟩
  intro i mi
  change i∈x.pre.line.desk.shelf.axes at mi
  unfold role
  rw [trail.structural.1]
  rw [trail.structural.2.2.2.1] at mi
  exact c.photo.idle i mi

def paint:=Cmd.both Chrono.Relay.Dye.prepare allIdle

theorem dyed (r:Realized sc u x k tx)
    (st:Began ρ N P₀ (wayPoint r δ).2 a₀ R L) (lost:atReg ρ .old k)
    (low:2≤N) (sp:Small b (N+1)) (d:PaintData h u x k N)
    (event:RoundState.Trigger r.pre.state δ)
    (old:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket)
    (book:y.book=ticket.result.book) (line:y.line=ticket.result.front)
    (live:∀i∈axes x.pre,i<N) (space:∀i∈axes y,i<N)
    (base:Panel h N u x.book (some k) (plan r δ)):
    ∃o q,Exec h ρ paint o q ∧ q+1≤2000*N ∧ Guard h o ∧
      Panel o N u x.book (some k) (plan r δ) ∧
      ∀i∈axes y,get o .gram 8 16 i=bit (decide (role y i=.idle)):=by
  obtain ⟨_,_,claim,U₀,valid,tree⟩:=planned r event old live book
  obtain ⟨z,e,m,forest,v⟩:=Chrono.Relay.Dye.forest st.toConst sp st.terms st.left st.right valid tree base.rows base.live
  obtain ⟨o,q,run,cost,f,done⟩:=write r st.toConst st.terms sp lost (lifted st.space m d) forest event old claim
  have s:=st.space.down (show 8≤66 by decide)
  have g:=m.next f (by decide)
  have a:=Chrono.Relay.maintained v s f (by decide)
  have tr:tracks o 0 N (Chrono.block (plan r δ)):=fun i mi=>
    (f.gr _ s _ small_zero (by decide) _).trans (forest.rows _ mi)
  refine ⟨_,_,.both e run,by omega,g,panel st.space g base tr a,?_⟩
  intro i mi
  rw [done i (space _ mi),hue]
  congr 2
  exact propext (postIdle r event old line mi).symm

#print axioms dyed
end Dormant
end WordAudit.Schur
