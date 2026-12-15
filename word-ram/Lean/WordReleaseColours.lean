import WordReleasePool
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


namespace Hue
open Dormant
open WordOrbit.Stamp.Color (Tags read)
local notation "rosters" => Station.splitPool u x.book k x.routes
local notation "cover" => Nest.shield x.book k x.book.cs

def starts (u:Input F P) (x:Sheet F P) (k i:Nat):Bool:=
  if (qtile u x k).key i<grand u then decide (i=2*(qtile u x k).key i)
  else !(Nest.shield x.book k x.book.cs i)

theorem begins (r:Realized sc u x k tx) (m:i∈Scatter.remain u x k) (on:x.book.sets k i=true):
    starts u x k i=true ↔ i=(rosters ((Q).key i)).stem:=by
  obtain ⟨mi,nt,_⟩:=Scatter.away r m
  have h:=r.pre.state.mounted.st
  have dock:=Slice.docket h r.pre.state.mounted.stock.cab
  have cover₀:=Nest.covered (i:=i) dock r.sites.mem (List.Subset.refl _)
  rcases r.sites.car i (h.rowOrder.mem_iff.mp mi) on nt with flat|⟨j,child⟩
  · have e:(Q).key i=i/2:=flat.keys _ rfl
    simp only [starts,e,ite_eq_left flat.small,decide_eq_true_eq]
    rw [Station.splitPool,ite_eq_left flat.small]
    rfl
  have e:(Q).key i=grand u+j:=(child.home _ child.owned).2.2
  rw [starts,e,ite_eq_right (by omega),Station.splitPoolAt]
  change (!cover i)=true ↔ i=x.book.stalk j
  constructor
  · intro ne
    by_contra off
    have key:=List.mem_of_mem_erase child.key
    have subset:=h.escrow.unique.mem_erase_iff.mp child.key
    have covers:=dock.below key r.sites.mem
      (child.home _ (Reopen.cabin_iff.mpr (.inl (dock.both key).1))).1
    have v:cover i=true:=cover₀.mpr ⟨j,key,subset.1,covers,(Reopen.cabin_iff.mp child.owned).resolve_right off⟩
    rw [v] at ne;contradiction
  intro eq
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨l,ml,ne,_,yes⟩:=cover₀.mp hit
  rw [eq] at yes
  exact Bool.false_ne_true ((child.clear _ (h.escrow.unique.mem_erase_iff.mpr ⟨ne,ml⟩)).symm.trans yes)

variable {A₀:Log F P} {outer lev:Nat} {xs₀:Legs} {arc:Nat→Nat→Prop}
local notation "expanded" => Log.cascade q pool A₀ outer xs₀
local notation "rawRows" => A₀.desk.s.g.block

theorem inlet (path:Route (Driven q pool) arc e p xs₀) (placed:A₀.Packed q pool outer lev xs₀):
    A₀.desk.s.mouth (conduit outer xs₀)=e ∧
      A₀.desk.s.prev (rawRows e)=some outer:=by
  cases path <;> simp only [Book.mouth,Cutout.neck,conduit,ite_true,List.nil_append,List.map_cons,List.headD_cons]
  all_goals exact ⟨(congrArg _ placed.1.address.symm).trans placed.1.input,placed.1.parent⟩

theorem untouched (away:∀j d,(j,d)∈xs₀→ rawRows i≠rawRows j):
    (expanded).desk.s.g.role i=A₀.desk.s.g.role i ∧
    (expanded).desk.s.candidate i=A₀.desk.s.candidate i:=by
  induction xs₀ generalizing A₀ outer with
  | nil=>exact ⟨rfl,rfl⟩
  | cons z ys ih=>
    rcases z with ⟨j,k⟩
    let B:=A₀.wake (pool (q.key j)) outer j
    obtain ⟨a,b⟩:=ih (A₀:=B) (outer:=k) (fun j d m=>away j d (List.mem_cons_of_mem _ m))
    have no:=away j k List.mem_cons_self
    exact ⟨a.trans (ite_eq_right no),b.trans (ite_eq_right no)⟩

theorem cold (r:Realized sc u x k tx) (event:RoundState.Trigger r.pre.state δ)
    (old:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket)
    (on:i∈(plan r δ).desk.shelf.axes) (off:touched (plan r δ) i=false):
    let a:=(plan r δ).desk.s
    (a.g.role i=.plus ↔ x.book.sets k i=false ∧ role x.pre i=.plus) ∧
      a.candidate i=if x.book.sets k i then false else (X₀).desk.s.candidate i:=by
  intro a
  let br:=r.pre.state.mounted.st.shiftBoard δ
  let pair:=wayPoint r δ
  let legs:=BoardCalendar.itinerary Q br k G₀ P₀ r.sites.mem
  let cells₀:=Station.dictionary X₀ x.book k Q rosters
  let body:=((s₀).before br δ).spread br k r.sites.mem δ Q pair.2 legs.length
  let raw:=Log.cascade Q rosters body P₀ legs
  let G₁:=(x.book.tick (X₀).desk (X₀).mark δ).wires ((X₀).desk.bump δ)
  have hand:Station.Cascade ((s₀).before br δ) br k G₀ P₀ r.sites.mem sc δ Q rosters pair.1 pair.2
      legs cells₀ G₁ a₀ (a₀+1) ticket.result.front.desk.s:=old.releasedCascade event rfl
  have away:∀j d,(j,d)∈legs→body.desk.s.g.block i≠body.desk.s.g.block j:=by
    intro j d m eq
    have h:touched (plan r δ) i=true:=by
      simp only [Chrono.touched,decide_eq_true_eq]
      refine ⟨on,?_⟩
      change raw.desk.s.g.block i∈(conduit P₀ legs).keys raw.desk.s.g.block
      obtain ⟨_,_,v⟩:=Log.Packed.atLeg hand.thread.route hand.thread.placed m
      have row:raw.desk.s.g.block i=raw.desk.s.g.block j:=by
        rw [(Log.chart (s:=body) (q:=Q) (pool:=rosters) (r:=P₀) (xs:=legs)).2.1]
        exact eq
      simp only [Cutout.keys,conduit,ite_true,List.nil_append,List.mem_map,List.mem_reverse]
      exact ⟨d,⟨(j,d),m,rfl⟩,(row.trans v.address).symm⟩
    exact Bool.false_ne_true (off.symm.trans h)
  obtain ⟨same,ret⟩:=untouched (q:=Q) (pool:=rosters) (outer:=P₀) away
  obtain ⟨mem,_,ne⟩:=Scatter.away r ((oldIdle r event old).1.mem_iff.mp on)
  have use:x.book.sets k i=true ↔
      (X₀).desk.s.g.block i=(X₀).desk.s.g.block (x.book.stalk k):=by
    have v:=r.pre.state.mounted.st.tagAll r.sites.mem r.sites.pay mem
    exact ⟨fun h=>(v.mp h).1,fun e=>v.mpr ⟨e,ne⟩⟩
  change ((raw.desk.dim cells₀).s.g.role i=.plus ↔ _) ∧ raw.desk.s.candidate i=_
  rw [Desk.dimPlus,same,ret]
  change ((if (X₀).desk.s.g.block i=(X₀).desk.s.g.block (x.book.stalk k)
    then .idle else role x.pre i)=.plus ↔ _) ∧
    (if (X₀).desk.s.g.block i=(X₀).desk.s.g.block (x.book.stalk k) then false
      else (X₀).desk.s.candidate i)=_
  simp only [←use]
  cases x.book.sets k i <;> simp


theorem sends (r:Realized sc u x k tx)
    (mi:i∈Scatter.remain u x k) (on:x.book.sets k i=true)
    (mj:j∈Scatter.remain u x k) (on':x.book.sets k j=true)
    (same:(Q).key i=(Q).key j)
    (off:¬(rosters ((Q).key j)).send j j) :
    (rosters ((Q).key j)).send j i ↔
      (rosters ((Q).key i)).site i ∧ i≠j ∧ ¬(cover i=true ∧ cover j=true):=by
  by_cases tiny:(Q).key j<grand u
  · have clean (l:Nat) (mem:l∈Scatter.remain u x k) (set:x.book.sets k l=true) (small:(Q).key l<grand u):
        cover l=false ∧ (rosters ((Q).key l)).site l:=by
      rcases storedSite r mem set with yes|⟨_,_,_,large,_⟩
      · exact yes
      omega
    obtain ⟨fi,si⟩:=clean i mi on (same.symm ▸ tiny)
    obtain ⟨fj,sj⟩:=clean j mj on' tiny
    rw [same] at si
    rw [fi,same]
    simp only [Station.splitPool,ite_eq_left tiny,Desk.pairRoster,Roster.site,
      Roster.send,ForestLine.mate,List.mem_singleton] at si sj ⊢
    simp only [Bool.false_eq_true,false_and,not_false_eq_true,and_true];split <;> omega
  have a:(cover i=false) ↔ i=(rosters ((Q).key j)).stem:=by
    have b:=begins r mi on
    rw [starts,same,ite_eq_right tiny,Bool.not_eq_true'] at b
    exact b
  have b:=begins r mj on'
  rw [starts,ite_eq_right tiny,Bool.not_eq_true'] at b
  rw [same]
  unfold Roster.send at off ⊢
  unfold Roster.site
  grind only

theorem inletGate (path:Route (Driven q pool) arc e p xs₀) (placed:A₀.Packed q pool outer lev xs₀):
    A₀.desk.s.gate (rawRows e)=e:=by
  cases path <;> exact placed.1.input

#print axioms sends
#print axioms cold
end Hue
end WordAudit.Schur
