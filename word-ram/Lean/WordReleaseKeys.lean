import WordReleaseCut
import WordAuditRoomBasic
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
variable {a:Desk F P} {U₀:Units a.s.g Nat} {l₀:List Nat}

open Chrono (touched)
open Ingest (bit dir)


namespace Layer
open WordField (Change live)
open WordField.Return (reduced)
open WordRAM.Native.Consult.Track.Flow.Fuse.Wire (cutAt budget cutRun)
open WordRAM.Native.Consult.Track.Flow.Fuse.Stage.Layout (Region)
open WordRAM.Native.Consult.Track.Flow.Fuse.Stage (flushUnit)
open StencilStartup (directory)
open StencilPort (header)
open FiveBound (width)
open RollKernel (Recipe)
open WordOrbit.Address (advance fresh)
variable {ℓ:Nat} {recipe:Recipe .rect (2*ℓ) (4*ℓ+1)}
local notation "DR" => Prod.fst (x.book.link k)
local notation "DC" => Prod.snd (x.book.link k)
local notation "DY" => x.book.stalk k
local notation "DD" => directory recipe.tab u.n
local notation "WW" => FiveBound.width u.n
local notation "HH" => StencilPort.header recipe.tab

def markOffset (x:Sheet F P):=Desk.spare ((axes x).map x.line.desk.s.g.block)
theorem keySplit (r:Realized sc u x k tx) (δ:ParityPrice.Lex P) (i:Nat):
    (plan r δ).desk.s.g.block i=
      if (X₀).desk.s.g.block i=(X₀).desk.s.g.block DY then (s₀).offset+(Q).key i else (X₀).desk.s.g.block i:=by
  let st:=r.pre.state.mounted.st
  let B:=st.shiftBoard δ
  let pool₀:=Station.splitPool u x.book k x.routes
  let pair:=wayPoint r δ
  let xs₀:=BoardCalendar.itinerary Q B k G₀ P₀ r.sites.mem
  have same:=congrFun (Thread.table (s:=(s₀).before B δ) (b:=B) (m:=r.sites.mem) (xs:=xs₀)
    (q:=Q) (δ:=δ) (p:=pair.2) (r:=P₀) (pool:=pool₀)).2.1 i
  exact same

theorem peakBlock (r:Realized sc u x k tx) (event:RoundState.Trigger r.pre.state δ)
    (old:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket):
    let g:=plan r δ
    ∃i∈(Q).ports,g.desk.s.tipKey g.fork=(s₀).offset+(Q).key i:=by
  intro g
  let st:=r.pre.state.mounted.st
  let B:=st.shiftBoard δ
  let pool₀:=Station.splitPool u x.book k x.routes
  let pair:=wayPoint r δ
  let xs₀:=BoardCalendar.itinerary Q B k G₀ P₀ r.sites.mem
  let cells₀:=Station.dictionary X₀ x.book k Q pool₀
  let G₁:=(x.book.tick (X₀).desk (X₀).mark δ).wires ((X₀).desk.bump δ)
  have hand:Station.Cascade ((s₀).before B δ) B k G₀ P₀ r.sites.mem sc δ Q pool₀ pair.1 pair.2
      xs₀ cells₀ G₁ a₀ (a₀+1) ticket.result.front.desk.s:=old.releasedCascade event rfl
  obtain ⟨opened,tree⟩:=old.openedFork event rfl
  have bound (i:Nat) (m:i∈xs₀.map Prod.snd):i∈(Q).ports:=by
    obtain ⟨⟨j,y⟩,mm,rfl⟩:=List.mem_map.mp m
    exact (hand.layout.layout.pairFacts (hand.thread.route.member mm).1.swap).1
  have law:Fork opened.family P₀ pair.2 (conduit P₀ xs₀):=tree
  rcases headWay (a:=g.desk) (l₀:=xs₀.map Prod.snd) law.right with ⟨nil,_⟩|⟨ys,rev⟩
  · have h:=law.nonempty; simp [conduit] at h nil; simp [nil] at h
  have port:=bound pair.2 (List.mem_reverse.mp (by rw [rev];exact List.mem_cons_self))
  refine ⟨pair.2,port,?_⟩
  have lead:g.desk.s.tipKey g.fork=g.desk.s.g.block pair.2:=chargeKey (a:=g.desk) law
  rw [lead]
  exact (keySplit r δ pair.2).trans (ite_eq_left (Reply.on_port r port).1)

theorem keyRange (r:Realized sc u x k tx) (event:RoundState.Trigger r.pre.state δ)
    (old:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket)
    (trail:Sweeper.Pass sc u x.book x.line (Sweeper.order x.line) X₀) (line:y.line=ticket.result.front)
    (small:∀i∈axes x.pre,i<N) (ids:∀i∈x.book.cs,i<N) (size:grand u≤N):
    ∀i∈axes y,(i∈axes x ∧ y.line.desk.s.g.block i=x.line.desk.s.g.block i) ∨
      (markOffset x≤y.line.desk.s.g.block i ∧ y.line.desk.s.g.block i<markOffset x+2*N):=by
  let g:=plan r δ
  have ax:(X₀).desk.shelf.axes=x.line.desk.shelf.axes:=trail.structural.2.2.2.1
  have same:(X₀).desk.s=x.line.desk.s:=trail.structural.1
  have key:(s₀).offset=markOffset x:=by
    change Desk.spare ((X₀).desk.shelf.axes.map (X₀).desk.s.g.block)=_
    rw [ax,same];rfl
  have low (i:Nat) (lt:i<N):(Q).key i<2*N:=by
    have h:(Q).key i<grand u+N:=by
      apply WordAudit.Room.fresh (w:=Station.forgetKey x.book k) _ lt
      intro _ m;exact ids _ (List.mem_of_mem_erase m)
    omega
  have keep (i:Nat) (m:i∈g.desk.shelf.axes):
      (i∈axes x ∧ g.desk.s.g.block i=x.line.desk.s.g.block i) ∨
      (markOffset x≤g.desk.s.g.block i ∧ g.desk.s.g.block i<markOffset x+2*N):=by
    have u:=(debit r event old).1 i m
    have t:=low i (small i u)
    have eq:g.desk.s.g.block i=_:=keySplit r δ i
    rw [eq,key,same]
    split
    · right;omega
    exact .inl ⟨by unfold axes;rw [←ax];exact u,rfl⟩
  obtain ⟨j,m,q⟩:=peakBlock r event old
  have q₀:markOffset x≤g.desk.s.tipKey g.fork ∧ g.desk.s.tipKey g.fork<markOffset x+2*N:=by
    have lo:=low _ (small _ (Build.physical r m))
    rw [show g.desk.s.tipKey g.fork=_ from q,key]
    omega
  intro i mi
  change i∈y.line.desk.shelf.axes at mi
  have ans:y.line.desk=if ticket.result.spent then g.desk.clip g.fork a₀ (a₀+1) else g.desk:=resultDesk r old line
  rw [ans] at mi ⊢
  split
  next on=>
    rw [ite_eq_left on] at mi
    change i∈(g.desk.shelf.applyClip (g.desk.tag g.fork a₀ (a₀+1))).axes at mi

    simp only [Desk.clip,Book.fold,Cutout.fuse]
    split
    · exact .inr q₀
    next ne=>
      split
      · exact .inr q₀
      exact keep i ((Shelf.axisRead.mp mi).resolve_right (fun h=>ne h.2))
  next off=>
    rw [ite_eq_right off] at mi
    exact keep i mi
#print axioms keyRange
end Layer
end WordAudit.Schur
