import WordReleaseFlags
import WordReleaseSchur
import WordFieldOne
import WordFieldFrozen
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
local notation "rosters" => Station.splitPool u x.book k x.routes
local notation "DR" => Prod.fst (x.book.link k)
local notation "DC" => Prod.snd (x.book.link k)
local notation "DY" => x.book.stalk k

noncomputable def zed (r:Realized sc u x k tx) (δ:ParityPrice.Lex P): Frontline F P :=
  ⟨(plan r δ).desk,Station.remarks s₀ DY (X₀).mark Q rosters (Station.occupied x.book k (Q).key),
    Station.dictionary X₀ x.book k Q rosters⟩

theorem result (r:Realized sc u x k tx)
    (old:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket)
    (line:y.line=ticket.result.front):
    y.line=if ticket.result.spent then latch (zed r δ) (plan r δ).fork a₀ (a₀+1) else zed r δ:=by
  have take:=old.cash
  simp only [Station.pull,old.selected,dite_eq_left old.mature.1,Option.some.injEq] at take
  rw [line,←take]
  unfold Station.withPages
  simp only [Log.present (s:=s₀) (b:=r.pre.state.mounted.st.shiftBoard δ) (k:=k) (m:=old.mature.1) (δ:=δ)]
  unfold Pocket.put Settlement.done
  split <;> rfl

theorem debit (r:Realized sc u x k tx) (event:RoundState.Trigger r.pre.state δ)
    (old:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket):
    let g:=plan r δ
    let s:=zed r δ
    (∀i,live s i→live X₀ i) ∧
    (X₀).desk.shelf.M DR DC≠0 ∧ live X₀ DY ∧ g.desk.s.mouth g.fork=(wayPoint r δ).1 ∧
    Change X₀ s (.openAt DR DC) [DY] ∧
    Change X₀ (reduced s.desk s.mark g.fork s.pool) (.openAt DR DC) [DY]:=by
  intro g s
  let st:=r.pre.state.mounted.st
  let br:=st.shiftBoard δ
  let pair:=wayPoint r δ
  let legs:=BoardCalendar.itinerary Q br k G₀ P₀ r.sites.mem
  let cells₀:=Station.dictionary X₀ x.book k Q rosters
  let G₁:=(x.book.tick (X₀).desk (X₀).mark δ).wires ((X₀).desk.bump δ)
  have hand:Station.Cascade ((s₀).before br δ) br k G₀ P₀ r.sites.mem sc δ Q rosters pair.1 pair.2
      legs cells₀ G₁ a₀ (a₀+1) ticket.result.front.desk.s:=old.releasedCascade event rfl
  have stack:=r.pre.state.mounted.stock
  obtain ⟨_,_,clean,cal⟩:=st.paidRefresh (l:=s₀) rfl stack.cab stack.vault stack.prior
    event.closed event.timed event.pos r.sites.mem r.sites.pay old.mature.2.2
  have next:=st.advance event.closed event.timed event.pos
  have jump:=next.refreshed.opensAt r.sites.mem r.sites.pay clean cal hand.layout hand.thread
  have changed:Change X₀ s (.openAt DR DC) [DY]:=⟨jump.keeps,jump.eq⟩
  have perm:=(Dormant.oldIdle r event old).1
  have inside:∀i,live s i→live X₀ i:=fun _ hi=>(Scatter.away r (perm.mem_iff.mp hi)).1
  refine ⟨inside,(st.sealed stack.cab r.sites.mem).1,(st.escrow.toNetwork.stalk r.sites.mem).1,
    (Hue.inlet hand.thread.route hand.thread.placed).1,changed,WordField.Return.drop changed ?_⟩
  intro l d ml md own ne hit
  have keep:live s l:=(changed.keeps _ _ ml md own (by simpa using ne)).1
  have touched₁:touched g l=true:=by
    simp only [Chrono.touched,decide_eq_true_eq]
    exact ⟨keep,hit⟩
  have on:=(Hue.hot r event old touched₁).inside
  have eq:=(st.tagAll r.sites.mem r.sites.pay ml).mp on
  exact ne (Option.some.inj (own.2.symm.trans ((congrArg (X₀).mark eq.1).trans (st.flag r.sites.mem r.sites.pay).1)))

#print axioms debit
end Layer
end WordAudit.Schur
