import WordReleaseLaw
import WordHighRooted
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
variable {A₀:Log F P} {outer base:Nat} {xs₀:Legs} {B₀:Birth F P}
local notation "expanded" => Log.cascade q pool A₀ outer xs₀
local notation "baseRows" => A₀.desk.s.g.block

theorem cascade:
    (expanded).desk.s.g.role i=.idle ↔
      (∀j d,(j,d)∈xs₀→baseRows i≠baseRows j) ∧ A₀.desk.s.g.role i=.idle:=by
  induction xs₀ generalizing A₀ outer with
  | nil=>simp [Log.cascade]
  | cons v rest ih=>
    rcases v with ⟨j,d⟩
    rw [Log.cascade,ih]
    change (∀j d,(j,d)∈rest→A₀.desk.s.g.block i≠A₀.desk.s.g.block j) ∧
      (if A₀.desk.s.g.block i=A₀.desk.s.g.block j then (if (pool (q.key j)).send j i then .plus else .minus)
      else A₀.desk.s.g.role i)=.idle ↔ _
    simp only [List.mem_cons,Prod.mk.injEq]
    constructor
    · rintro ⟨rest,hi⟩
      refine ⟨?_,by split at hi <;> grind only⟩
      rintro l m (⟨rfl,rfl⟩|e)
      · intro eq;rw [ite_eq_left eq] at hi;split at hi <;> contradiction
      exact rest l m e
    rintro ⟨f,h⟩
    rw [ite_eq_right (f j d (.inl ⟨rfl,rfl⟩))]
    exact ⟨fun a b m=>f a b (.inr m),h⟩

theorem path (edges:∀j d,(j,d)∈xs₀→(expanded).desk.s.g.block j=(expanded).desk.s.g.block d):
    (expanded).desk.s.g.role i=.idle ↔
      (expanded).desk.s.g.block i∉(conduit outer xs₀).keys (expanded).desk.s.g.block ∧
        A₀.desk.s.g.role i=.idle:=by
  rw [cascade]
  rw [(Log.chart (s:=A₀) (q:=q) (pool:=pool) (xs:=xs₀) (r:=outer)).2.1] at edges ⊢
  simp only [Cutout.keys,conduit,ite_true,List.nil_append,List.mem_map,List.mem_reverse]
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro f ⟨d,⟨⟨j,k⟩,m,rfl⟩,v⟩
    exact f j k m (v.symm.trans (edges j k m).symm)
  intro f j d m eq
  exact f ⟨d,⟨(j,d),m,rfl⟩,((edges j d m).symm.trans eq.symm)⟩

theorem oldIdle (r:Realized sc u x k tx) (event:RoundState.Trigger r.pre.state δ)
    (old:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket):
    let g:=plan r δ
    let roster:=Station.splitPool u x.book k x.routes
    g.desk.shelf.axes.Perm (Scatter.remain u x k) ∧
    ∀i∈g.desk.shelf.axes,g.desk.s.g.role i=.idle ↔
      touched g i=false ∧ (if x.book.sets k i then (roster ((Q).key i)).site i
        else role x.pre i=.idle):=by
  intro g roster
  let br:=r.pre.state.mounted.st.shiftBoard δ
  let pair:=wayPoint r δ
  let legs:=BoardCalendar.itinerary Q br k G₀ P₀ r.sites.mem
  let cells₀:=Station.dictionary X₀ x.book k Q roster
  let body:=((s₀).before br δ).spread br k r.sites.mem δ Q pair.2 legs.length
  let raw:=Log.cascade Q roster body P₀ legs
  let G₁:=(x.book.tick (X₀).desk (X₀).mark δ).wires ((X₀).desk.bump δ)
  have hand:Station.Cascade ((s₀).before br δ) br k G₀ P₀ r.sites.mem sc δ Q roster pair.1 pair.2
      legs cells₀ G₁ a₀ (a₀+1) ticket.result.front.desk.s:=old.releasedCascade event rfl
  have rank:g.desk.shelf.axes.Perm (Scatter.remain u x k):=
    (Scatter.agreement (pool:=roster) (xs₀:=legs) (cells:=cells₀) (p₀:=pair.2)
      (s:=s₀) r rfl hand.paid).1
  have edge:∀j d,(j,d)∈legs→ raw.desk.s.g.block j=raw.desk.s.g.block d:=by
    intro j d m
    obtain ⟨_,_,v⟩:=Log.Packed.atLeg hand.thread.route hand.thread.placed m
    exact v.address
  refine ⟨rank,?_⟩
  intro i mi
  obtain ⟨mem,_,ne⟩:=Scatter.away r (rank.mem_iff.mp mi)
  have on:x.book.sets k i=true ↔
      (X₀).desk.s.g.block i=(X₀).desk.s.g.block (x.book.stalk k):=by
    have v:=r.pre.state.mounted.st.tagAll r.sites.mem r.sites.pay mem
    exact ⟨fun h=>(v.mp h).1,fun e=>v.mpr ⟨e,ne⟩⟩
  change (raw.desk.dim cells₀).s.g.role i=.idle ↔ _
  rw [Desk.dimIdle,path (A₀:=body) (q:=Q) (pool:=roster) (outer:=P₀) (xs₀:=legs) edge]
  have off:touched g i=false ↔ raw.desk.s.g.block i∉(conduit P₀ legs).keys raw.desk.s.g.block:=by
    simp only [Chrono.touched,mi,true_and,decide_eq_false_iff_not];rfl
  rw [off]
  change (_ ∧ (if (X₀).desk.s.g.block i=(X₀).desk.s.g.block (x.book.stalk k)
    then .idle else role x.pre i)=.idle) ∧ (if x.book.sets k i then roster ((Q).key i)
    else (X₀).pool i).site i ↔ _
  by_cases yes:x.book.sets k i=true
  · rw [ite_eq_left yes,ite_eq_left yes,ite_eq_left (on.mp yes)];simp [raw]
  have site:role x.pre i=.idle→((X₀).pool i).site i:=fun h=>
    (r.pre.state.mounted.st.armed.ready.rest _ mem h).2.1
  rw [ite_eq_right yes,ite_eq_right yes,ite_eq_right (fun e=>yes (on.mpr e))]
  grind only

theorem postIdle (r:Realized sc u x k tx) (event:RoundState.Trigger r.pre.state δ)
    (old:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket)
    (line:y.line=ticket.result.front) (m:i∈axes y):
    let g:=plan r δ
    role y i=.idle ↔ i∈g.desk.shelf.axes ∧ g.desk.s.g.role i=.idle:=by
  intro g
  have perm:=(oldIdle r event old).1
  have eq:=resultDesk r old line
  change i∈y.line.desk.shelf.axes at m
  change y.line.desk.s.g.role i=.idle ↔ _
  rw [eq] at m ⊢
  split at m
  next yes=>
    rw [ite_eq_left yes]
    have same:i∈g.desk.shelf.axes → ¬(i=g.tip ∨ i=g.bud):=by
      intro v
      have h:=Desk.spareGt (Scatter.away r (perm.mem_iff.mp v)).1
      change i<g.tip at h
      change ¬(i=g.tip ∨ i=g.tip+1)
      omega
    obtain ⟨opened,tree⟩:=old.openedFork event (show (s₀).desk=(X₀).desk by rfl)
    constructor
    · intro hi
      change (g.desk.s.fold g.fork g.tip g.bud).g.role i=.idle at hi
      have cases:i∈g.desk.shelf.axes ∨ i=g.tip ∨ i=g.bud:= (Shelf.axisRead.mp m).imp_right And.right
      simp only [Book.fold] at hi
      grind only
    rintro ⟨v,hi⟩
    have away:¬g.desk.s.activeKey g.fork (g.desk.s.g.block i):=by
      intro hit
      obtain ⟨j,plus,e⟩:=tree.points hit
      exact opened.idle i v hi j plus e
    change (g.desk.s.fold g.fork g.tip g.bud).g.role i=.idle
    simp only [Book.fold,ite_eq_right (same v),ite_eq_right away,hi]
  next no=>
    rw [ite_eq_right no]
    exact ⟨fun h=>⟨m,h⟩,And.right⟩

#print axioms oldIdle
#print axioms postIdle
local notation "rosters" => Station.splitPool u x.book k x.routes
local notation "cover" => Nest.shield x.book k x.book.cs
theorem storedSite (r:Realized sc u x k tx) (m:i∈Scatter.remain u x k)
    (on:x.book.sets k i=true):
    (cover i=false ∧ (rosters ((Q).key i)).site i) ∨
    (cover i=true ∧ ∃j∈x.book.cs,(Q).key i=grand u+j ∧
      ((rosters ((Q).key i)).site i ↔ i∈x.routes j)):=by
  obtain ⟨mi,nt,_⟩:=Scatter.away r m
  have h:=r.pre.state.mounted.st
  have dock:=Slice.docket h r.pre.state.mounted.stock.cab
  have cover₀:=Nest.covered (i:=i) dock r.sites.mem (List.Subset.refl _)
  have clear (a:∀j∈x.book.cs.erase k,x.book.sets j i=false):cover i=false:=by
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨j,mj,ne,_,yes⟩:=cover₀.mp hit
    exact Bool.false_ne_true ((a _ (h.escrow.unique.mem_erase_iff.mpr ⟨ne,mj⟩)).symm.trans yes)
  rcases r.sites.car i (h.rowOrder.mem_iff.mp mi) on nt with flat|⟨j,child⟩
  · have e:(Q).key i=i/2:=flat.keys _ rfl
    refine .inl ⟨clear flat.bare,?_⟩
    rw [e,Station.splitPool,ite_eq_left flat.small]
    simp only [Roster.site,Desk.pairRoster,ForestLine.mate,List.mem_singleton];omega
  have e:(Q).key i=grand u+j:=(child.home _ child.owned).2.2
  have key:=List.mem_of_mem_erase child.key
  by_cases eq:i=x.book.stalk j
  · refine .inl ⟨clear (by rw [eq];exact child.clear),?_⟩
    rw [e,Station.splitPoolAt]
    exact .inl eq
  have subset:=h.escrow.unique.mem_erase_iff.mp child.key
  have covers:=dock.below key r.sites.mem
    (child.home _ (Reopen.cabin_iff.mpr (.inl (dock.both key).1))).1
  refine .inr ⟨cover₀.mpr ⟨j,key,subset.1,covers,(Reopen.cabin_iff.mp child.owned).resolve_right eq⟩,
    j,key,e,?_⟩
  rw [e,Station.splitPoolAt]
  simp [Roster.site,eq]
#print axioms storedSite
end Dormant
end WordAudit.Schur
