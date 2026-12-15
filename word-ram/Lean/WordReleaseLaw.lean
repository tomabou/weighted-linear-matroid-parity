import WordReleaseActual
import WordGaugeMarkerPass
import WordReleaseFinal
import WordClockTransientCommit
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

theorem headWay (way:Way U₀ i l₀ j):
    l₀=[] ∧ i=j ∨ ∃ys,l₀.reverse=j::ys:=by
  induction way with
  | last=>exact .inl ⟨rfl,rfl⟩
  | next _ _ _ ih=>
    rcases ih with ⟨rfl,rfl⟩|⟨ys,eq⟩
    · exact .inr ⟨[],rfl⟩
    rw [List.reverse_cons,eq]
    exact .inr ⟨_,rfl⟩

theorem chargeKey (fork:Fork U₀ i j (conduit i xs)):
    a.s.tipKey (conduit i xs)=a.s.g.block j:=by
  rcases headWay (a:=a) (l₀:=xs.map Prod.snd) fork.right with ⟨nil,_⟩|⟨ys,rev⟩
  · have h:=fork.nonempty; simp [conduit] at h nil; simp [nil] at h
  simp [Book.tipKey,Cutout.leader,Cutout.keys,conduit,rev]

theorem resultDesk (r:Realized sc u x k tx)
    (old:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket)
    (line:y.line=ticket.result.front):
    let B:=plan r δ
    y.line.desk=if ticket.result.spent then B.desk.clip B.fork B.tip B.bud else B.desk:=by
  intro B
  have take:=old.cash
  simp only [Station.pull,old.selected,dite_eq_left old.mature.1,Option.some.injEq] at take
  rw [line,←take]
  unfold Station.withPages
  simp only [Log.present (s:=s₀) (b:=r.pre.state.mounted.st.shiftBoard δ) (k:=k) (m:=old.mature.1) (δ:=δ)]
  unfold Pocket.put Settlement.done
  split <;> rfl

structure FoldData (B:Birth F P) (N j:Nat):Prop where
  stem:B.desk.s.before B.fork=some B.root
  sender:B.desk.s.g.role j=.plus
  leader:B.desk.s.tipKey B.fork=B.desk.s.g.block j
  on:j∈B.desk.shelf.axes
  room:j<N

theorem planFold (r:Realized sc u x k tx)
    (U₁:Units (plan r δ).desk.s.g Nat) (v:Valid N (plan r δ) U₁)
    (fork:Fork U₁ P₀ (wayPoint r δ).2 (plan r δ).fork):
    FoldData (plan r δ) N (wayPoint r δ).2:=by
  have pj:=ParitySenderTrack.finish fork.right
  exact ⟨Log.closedStem,pj,chargeKey (a:=(plan r δ).desk) fork,v.live _ pj,v.scope _ (v.live _ pj)⟩

namespace FoldData
variable {B₀:Birth F P}
def post (g:Birth F P):=g.desk.clip g.fork g.tip g.bud
def hotKey (g:Birth F P) := g.desk.s.tipKey g.fork+1
theorem read (d:FoldData B₀ N j) (tr:tracks h 0 N (block B₀)):
    get h .gram 8 0 j=hotKey B₀:=by
  rw [tr _ d.room,Chrono.block,ite_eq_left d.on,hotKey,d.leader]

theorem row (d:FoldData B₀ N j) (i:Nat):
    number (post B₀) i=if i=B₀.bud ∨ B₀.mask i=true then hotKey B₀ else block B₀ i:=by
  have e:i∈(post B₀).shelf.axes ↔
      i∈B₀.desk.shelf.axes ∨ i=B₀.tip ∨ i=B₀.bud:=by
    rw [post,Desk.clip]
    dsimp only
    rw [Shelf.axisRead]
    change _ ∨ B₀.desk.s.before B₀.fork≠none ∧ _ ↔ _
    rw [d.stem]
    simp [Desk.tag,Cutout.clip]
  rw [number]
  change (if _ then (if i=B₀.tip ∨ i=B₀.bud then B₀.desk.s.tipKey B₀.fork
    else B₀.fork.fuse B₀.desk.s.g.block i)+1 else 0)=_
  simp only [e, Birth.mask, PortChart.Exit.area,decide_eq_true_eq,Cutout.fuse,hotKey,Book.tipKey,Chrono.block]
  grind only
end FoldData
#print axioms resultDesk
#print axioms planFold
#print axioms FoldData.row
end WordAudit.Schur
