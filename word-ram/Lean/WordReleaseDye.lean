import WordReleaseIdleLaw
import WordGaugeStation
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
open Chrono.Relay.Wing (SavedDims Payload enter enterAt)
open Salary.Roster.Journal (Placed)
open WordRAM.FieldCPU.ContactSeed.CopyMap (History)
variable {Y J:File b} {birth:Birth F P} {paid:Bool}

open WordAudit.Pairs.Build (Arms)
open WordAudit.Foreign.Weave (response)
open PortController (grand)
local notation "a₀" => x.pre.stamp
local notation "s₀" => x.pre.log
variable {i:Nat}

open Chrono.Tint.Photo (Taken)
open Repair.Reseat (notClock)
open Bias.Pay.Cycle (ArchiveFrame Rooted)
open WordRAM.Native.Centers (Intact)
open Bias.Pay (Current Pool)

open ParityUnits ParitySenderTrack
open Chrono (block)
open Chrono.Double (Valid)
local notation "cut" => (plan r δ)
variable {a:Desk F P} {U₀:Units a.s.g Nat} {l₀:List Nat}

open Chrono (touched)
open Ingest (bit dir)

namespace Dormant
open WordWide (lit)
open Chrono (readAt)
open Chrono.Tint (iteE)
open Ingest (inc)
local notation "rosters" => Station.splitPool u x.book k x.routes
local notation "cover" => Nest.shield x.book k x.book.cs

def Routes (h:Mem b) (x:Sheet F P) (N:Nat):Prop:=
  ∀j∈x.book.cs,∀i<N,get h .gram 15 j (dir i)=bit (decide (i∈x.routes j))

structure PaintData (h:Mem b) (u:Input F P) (x:Sheet F P) (k N:Nat) :Prop where
  stash:Build.Hidden h N x.pre.log.offset (grand u) k
  axis:Nest.Axis h N (Nest.shield x.book k x.book.cs)
  prior:∀i∈axes x.pre,get h .gram 28 16 i=bit (decide (role x.pre i=.idle))
  mask:∀i<N,get h .gram 7 k (dir i)=bit (x.book.sets k i)
  book:Routes h x N

def offsetE:=Chrono.Double.read 26 (.reg .terms)
def grandE:=Chrono.Double.read 26 (inc .terms)
def baseE:=Expr.add offsetE (.add grandE (.reg .labels))
def childE:=Expr.add (readAt 0) (.mul (.reg .scale) baseE)
def routeE:=Expr.load .gram (lit 15) childE (inc .inner)
def siteE:=iteE (readAt 22) routeE (.reg .labels)
def memberE:=Expr.load .gram (lit 7) (.reg .old) (inc .inner)
def priorE:=Expr.load .gram (lit 28) (lit 16) (.reg .inner)
def idleE:=Expr.test (readAt 0) .zero
  (.test Chrono.Double.test (iteE memberE siteE priorE) .zero)

theorem childRead (c:Const ρ) (len:atReg ρ .terms N) (sp:Small b (N+1))
    (si:atReg ρ .inner i) (d:PaintData h u x k N)
    (key:get h .gram 8 0 i=((s₀).offset+(grand u+j)+1:Nat)):
    Reads h ρ childE j:=by
  have large:Small b ((s₀).offset+(grand u+j)+1):=by
    have t:Fits b ((s₀).offset+(grand u+j)+1:Nat):=by rw [←key];exact Subtype.property _
    exact t
  have add:Small b (grand u + 1):=large.down (by omega)
  have sa:Small b ((s₀).offset+(grand u+1)):=large.down (by omega)
  have off:Reads h ρ offsetE (s₀).offset:=by
    rw [←d.stash.off]
    exact Chrono.Tint.Station.access c (by decide) (.reg len)
  have gr:Reads h ρ grandE (grand u):=by
    rw [←d.stash.size]
    exact Chrono.Tint.Station.access c (by decide) (.raw (Ingest.Const.incAt c _ len sp) (by decide))
  have ga:Reads h ρ (.add grandE (.reg .labels)) (grand u+1:Nat):=by
    rw [Int.natCast_add,Int.natCast_one]
    exact gr.added (.reg c.one) (by simpa using nat_fits add)
  have base:Reads h ρ baseE ((s₀).offset+(grand u+1):Nat):=by
    rw [Int.natCast_add]
    exact off.added ga (by simpa only [Int.natCast_add] using nat_fits sa)
  have raw:Reads h ρ (readAt 0) ((s₀).offset+(grand u+j)+1:Nat):=by
    rw [←key];exact Chrono.Tint.read8 c si (by decide)
  have got:=Reads.diff c raw base large sa
  rw [show (((s₀).offset+(grand u+j)+1:Nat):Int)-((s₀).offset+(grand u+1):Nat)=j by omega] at got
  exact got

theorem site (r:Realized sc u x k tx) (c:Const ρ) (len:atReg ρ .terms N) (sp:Small b (N+1))
    (si:atReg ρ .inner i) (mi:i<N) (d:PaintData h u x k N)
    (m:i∈Scatter.remain u x k) (on:x.book.sets k i=true)
    (key:get h .gram 8 0 i=Scatter.goal u x k (s₀).offset (Scatter.remain u x k) i)
    {a:Prop} [Decidable a] (law:a ↔ (rosters ((Q).key i)).site i):
    Reads h ρ siteE (bit (decide a)):=by
  have axis:Reads h ρ (readAt 22) (bit (cover i)):=by
    rw [←d.axis _ mi];exact Chrono.Tint.read8 c si (by decide)
  rcases storedSite r m on with ⟨flat,yes⟩|⟨inside,j,mj,e,see⟩
  · rw [flat] at axis
    rw [bit,ite_eq_left (decide_eq_true (law.mpr yes))]
    exact axis.yes (.reg c.one)
  rw [inside] at axis
  apply axis.no (by decide)
  rw [Scatter.goal,ite_eq_left m,ite_eq_left on,e] at key
  obtain ⟨cost,rd,le⟩:=childRead c len sp si d key
  have eq:decide a=decide (i∈x.routes j):=by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,decide_eq_true_eq];exact law.trans see
  rw [eq,←d.book j mj i mi]
  refine .raw (.load (c.literal _ (by decide)) rd (Ingest.Const.incAt c _ si (len.small.down mi))) ?_
  unfold routeE
  rw [load,show load (lit 15)=31 by decide,show load (inc .inner)=3 by decide]
  omega

def hue (g:Birth F P) (i:Nat):Int:=bit (decide (i∈g.desk.shelf.axes ∧ g.desk.s.g.role i=.idle))

theorem color (r:Realized sc u x k tx) (c:Const ρ) (len:atReg ρ .terms N) (sp:Small b (N+1))
    (lost:atReg ρ .old k) (si:atReg ρ .inner i) (mi:i<N) (d:PaintData h u x k N)
    (forest:Chrono.Double.Forest h N (plan r δ))
    (event:RoundState.Trigger r.pre.state δ)
    (old:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket)
    (claim:Scatter.goal u x k (s₀).offset (Scatter.remain u x k)=number (plan r δ).desk):
    Reads h ρ idleE (hue (plan r δ) i):=by
  have row:Reads h ρ (readAt 0) (block (plan r δ) i):=by rw [←forest.rows _ mi];exact Chrono.Tint.read8 c si (by decide)
  by_cases on:i∈(plan r δ).desk.shelf.axes
  · rw [Chrono.block,ite_eq_left on] at row
    apply row.no (by omega)
    have tst:Reads h ρ Chrono.Double.test (bit (touched (plan r δ) i)):=.raw
      (Chrono.Double.compare c forest mi si) (by decide)
    obtain ⟨perm,law⟩:=oldIdle r event old
    have m:=perm.mem_iff.mp on
    apply (show Reads h ρ Chrono.Double.test (bit (touched (plan r δ) i)) from tst).ite
    · intro hot
      have ne:¬(i∈(plan r δ).desk.shelf.axes ∧ (plan r δ).desk.s.g.role i=.idle):=fun t=>by
        have:=((law _ on).mp t.2).1;exact Bool.false_ne_true (this.symm.trans hot)
      rw [hue,bit,ite_eq_right (by simpa using ne)];exact .zero
    intro cold
    have hat:Reads h ρ memberE (bit (x.book.sets k i)):=by
      rw [←d.mask _ mi]
      exact .raw (.load (c.literal _ (by decide)) (var_read lost)
        (Ingest.Const.incAt c _ si (len.small.down mi))) (by decide)
    apply hat.ite
    · intro v
      apply site r c len sp si mi d m v
      · rw [claim];exact forest.rows i mi
      simp only [on,true_and,law i on,cold,ite_eq_left v]
    intro v
    have eq:hue (plan r δ) i=bit (decide (role x.pre i=.idle)):=by
      unfold hue
      congr 2
      simp only [on,true_and,law i on,cold,v,Bool.false_eq_true,ite_false]
    rw [eq,←d.prior _ (Scatter.away r m).1]
    exact .raw (.load (c.literal _ (by decide)) (c.literal _ (by decide)) (var_read si)) (by decide)
  rw [Chrono.block,ite_eq_right on,Int.natCast_zero] at row
  simp only [hue,on,false_and,decide_false,bit,Bool.false_eq_true,ite_false]
  exact row.yes .zero
#print axioms childRead
#print axioms site
#print axioms color

theorem shifted (c:Const ρ) (f:Chrono.Frame h prior 8 16)
    (d:PaintData h u x k N) (arm:Chrono.Double.Forest h N birth):
    PaintData prior u x k N ∧ Chrono.Double.Forest prior N birth:=by
  have eq (p:Nat) (lp:p≤66) (ne:p≠8) (j i:Nat):get prior .gram p j i=get h .gram p j i:=by
    have sm:Small b (WordRAM.idx b j).val:=(WordRAM.idx b j).isLt
    have t:=f.gr p (c.space.down lp) _ sm (.inl ne) i
    have e:WordRAM.idx b (WordRAM.idx b j).val=WordRAM.idx b j:=Fin.ext (idx_eq sm)
    unfold WordRAM.get at t;rw [e] at t;exact t
  have gr (j:Nat) (l:j≤66) (ne:j≠16):=f.gr 8 (c.space.down (by decide)) _ (c.space.down l) (.inr ne)
  have a:=gr 26 (by decide) (by decide)
  refine ⟨⟨⟨(a _).trans d.stash.off,(a _).trans d.stash.size,(a _).trans d.stash.rem⟩,
    fun i mi=>(gr 22 (by decide) (by decide) _).trans (d.axis _ mi),
    fun i mi=>(eq 28 (by decide) (by decide) _ _).trans (d.prior _ mi),
    fun i mi=>(eq 7 (by decide) (by decide) _ _).trans (d.mask _ mi),
    fun j mj i mi=>(eq 15 (by decide) (by decide) _ _).trans (d.book _ mj _ mi)⟩, 
    fun i m=>(gr 0 (by decide) (by decide) _).trans (arm.rows _ m),?_⟩
  intro i mi live
  rw [gr 5 (by decide) (by decide),gr 6 (by decide) (by decide)]
  exact arm.read i mi live

def cell:=Chrono.Double.putAt 16 (.reg .inner) idleE
def allIdle:=Cmd.loop .inner (.reg .terms) cell

theorem write (r:Realized sc u x k tx) (c:Const ρ) (len:atReg ρ .terms N) (sp:Small b (N+1))
    (lost:atReg ρ .old k) (d:PaintData h u x k N)
    (forest:Chrono.Double.Forest h N (plan r δ))
    (event:RoundState.Trigger r.pre.state δ)
    (old:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket)
    (claim:Scatter.goal u x k (s₀).offset (Scatter.remain u x k)=number (plan r δ).desk):
    ∃z q,Exec h ρ allIdle z q ∧ q≤4+1000*N ∧ Chrono.Frame h z 8 16 ∧
      ∀i<N,get z .gram 8 16 i=hue (plan r δ) i:=by
  have path (l:Nat) (hl:l≤N):
      ∃z q,Steps h ρ .inner cell l z q ∧ q≤1+1000*l ∧ Chrono.Frame h z 8 16 ∧
        ∀i<l,get z .gram 8 16 i=hue (plan r δ) i:=by
    induction l with
    | zero=>exact ⟨_,_,.start,by decide,.id,fun _ m=>by omega⟩
    | succ i ih=>
      obtain ⟨z,q,run,fee,f,done⟩:=ih (by omega)
      have s:Const (bind ρ .inner i):=⟨c.one,c.neg,c.space⟩
      have sm:=len.small.down (show i≤N by omega)
      have si:atReg (bind ρ .inner i) .inner i:=one_bound sm
      obtain ⟨a,arm⟩:=shifted c f d forest
      obtain ⟨n,v,le⟩:=color r s len sp lost si hl a arm event old claim
      have cap:n≤940:=Nat.le_trans le (by decide)
      have fit:Fits b (hue (plan r δ) i):=by
        unfold hue bit
        split
        · exact s.one.fit
        exact fits_zero
      refine ⟨_,_,.step run sm (.store (s.literal _ (by decide)) (s.literal _ (by decide))
        (var_read si) v),by change q+(17+33+1+n+1)+3≤_;omega,f.put _ _,?_⟩
      intro j mj
      rw [read_put _ _ _ (s.space.down (by decide)) (s.space.down (by decide))
        (len.small.down (by omega)) _ _ _ fit];simp
      split
      next eq=>rw [eq]
      exact done j (by omega)
  obtain ⟨z,q,r,le,f,done⟩:=path N (Nat.le_refl _)
  exact ⟨_,_,.loop (var_read len) r,by omega,f,done⟩

#print axioms write
end Dormant
end WordAudit.Schur
