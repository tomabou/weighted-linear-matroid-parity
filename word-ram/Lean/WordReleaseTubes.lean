import WordReleaseHot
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

open Chrono (readAt)
open Chrono.Tint.Station (access)
open Chrono.Tint (Model UpTo First Second)
open Chrono.Relay.Dye (Guard)

structure Packet (h:Mem b) (u:Input F P) (x:Sheet F P) (k N:Nat) (g:Birth F P):Prop where
  paint:PaintData h u x k N
  panel:Panel h N u x.book (some k) g
  gate:Wired h g.desk.s
  tree:Chrono.Double.Forest h N g

theorem reads (r:Realized sc u x k tx) (event:RoundState.Trigger r.pre.state δ)
    (old:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket)
    (st:Began ρ N P₀ (wayPoint r δ).2 a₀ R L)
    (live:∀i∈axes x.pre,i<N) (si:atReg ρ .inner i) (mi:i<N)
    (pkt:Packet h u x k N (plan r δ)) (hit:touched (plan r δ) i=true):
    let g:=plan r δ
    Reads h ρ equalE (bit (decide (i=door g i))) ∧
    Reads h ρ apartE (bit (!(cover i && cover (door g i)))) ∧
    Reads h ρ mouthE (bit (decide (i=g.desk.s.mouth g.fork))):=by
  intro g
  have h₀:=hot r event old hit
  obtain ⟨w,plus,same⟩:=h₀.plus
  obtain ⟨v,prev⟩:=h₀.parent
  have on:i∈g.desk.shelf.axes:=(_root_.of_decide_eq_true hit).1
  have bounds:∀i∈g.desk.shelf.axes,i<N:=fun i a=>live _ (Scatter.away r ((oldIdle r event old).1.mem_iff.mp a)).1
  have lim:=bounds _ h₀.gate
  have size:=st.terms.small.down (Nat.le_of_lt lim)
  have c:=st.toConst
  have row:Reads h ρ (readAt 0) (g.desk.s.g.block i+1:Nat):=by
    have v:=pkt.tree.rows _ mi
    rw [Chrono.block,ite_eq_left on] at v
    rw [←v];exact Chrono.Tint.read8 c si (by decide)
  have doorRead:Reads h ρ gateE (door g i):=by
    have t:Chrono.Tint.Entry.view h (g.desk.s.g.block i)=door g i:=by
      unfold door
      rw [←same]
      exact pkt.gate w plus
    rw [←t];exact access c (by decide) row
  have test:=Reads.equal c (.reg si) doorRead si.small size
  have m₀:Reads h ρ (readAt 22) (bit (cover i)):=by
    rw [←pkt.paint.axis _ mi];exact Chrono.Tint.read8 c si (by decide)
  have m₁:Reads h ρ (Chrono.Double.read 22 gateE) (bit (cover (door g i))):=by
    rw [←pkt.paint.axis _ lim];exact access c (by decide) doorRead
  refine ⟨test,Reads.neg c (m₀.conj m₁),?_⟩
  have top:get h .gram 8 4 (g.desk.s.g.block i+1)=v:=by
    rw [←same,pkt.panel.live.toTable.read (pkt.panel.live.room w plus)]
    apply congrArg Nat.cast
    change Chrono.Relay.parent h _=v
    rw [pkt.panel.live.valid w plus,same]
    change (upper g i).getD N=v
    rw [prev];rfl
  have small:Small b v:=by
    have t:Fits b (v:Nat):=by rw [←top];exact Subtype.property _
    exact t
  have prevRead:Reads h ρ prevE v:=by
    rw [←top];exact access c (by decide) row
  have tst:=test.conj (Reads.equal c prevRead (.reg st.left) small st.left.small)
  have e:decide (i=g.desk.s.mouth g.fork)=(decide (i=door g i) && decide (v=P₀)):=by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    rw [h₀.first,prev,Option.some.injEq]
  rw [e];exact tst
#print axioms reads
end Hue
end WordAudit.Schur
