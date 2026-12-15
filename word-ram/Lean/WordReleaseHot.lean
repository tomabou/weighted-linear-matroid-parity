import WordReleaseColours
import WordReleasePalette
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

def door (g:Birth F P) (i:Nat) :=g.desk.s.gate (g.desk.s.g.block i)
def upper (g:Birth F P) (i:Nat) :=g.desk.s.prev (g.desk.s.g.block i)

structure Hit (u:Input F P) (x:Sheet F P) (k:Nat) (g:Birth F P) (i:Nat):Prop where
  inside:x.book.sets k i=true
  gate:door g i∈g.desk.shelf.axes
  plus:∃w,g.desk.s.g.role w=.plus ∧ g.desk.s.g.block w=g.desk.s.g.block i
  parent:∃v,upper g i=some v
  first:i=g.desk.s.mouth g.fork ↔ i=door g i ∧ upper g i=some (WordAudit.Schur.parent x.pre.line x.book k)
  send:g.desk.s.g.role i=.plus ↔
    (Station.splitPool u x.book k x.routes ((qtile u x k).key i)).site i ∧ i≠door g i ∧
      ¬(Nest.shield x.book k x.book.cs i=true ∧ Nest.shield x.book k x.book.cs (door g i)=true)
  site:g.desk.s.candidate i=true ↔ (Station.splitPool u x.book k x.routes ((qtile u x k).key i)).site i

theorem hot (r:Realized sc u x k tx) (event:RoundState.Trigger r.pre.state δ)
    (old:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket)
    (hit:touched (plan r δ) i=true):Hit u x k (plan r δ) i:=by
  let g:=plan r δ
  let br:=r.pre.state.mounted.st.shiftBoard δ
  let pair:=wayPoint r δ
  let legs:=BoardCalendar.itinerary Q br k G₀ P₀ r.sites.mem
  let cells₀:=Station.dictionary X₀ x.book k Q rosters
  let body:=((s₀).before br δ).spread br k r.sites.mem δ Q pair.2 legs.length
  let raw:=Log.cascade Q rosters body P₀ legs
  let G₁:=(x.book.tick (X₀).desk (X₀).mark δ).wires ((X₀).desk.bump δ)
  have hand:Station.Cascade ((s₀).before br δ) br k G₀ P₀ r.sites.mem sc δ Q rosters pair.1 pair.2
      legs cells₀ G₁ a₀ (a₀+1) ticket.result.front.desk.s:=old.releasedCascade event rfl
  obtain ⟨opened,_⟩:=old.openedFork event (show (s₀).desk=(X₀).desk by rfl)
  simp only [Chrono.touched,decide_eq_true_eq] at hit
  obtain ⟨on,access⟩:=hit
  change raw.desk.s.g.block i∈(conduit P₀ legs).keys raw.desk.s.g.block at access
  simp only [Cutout.keys,conduit,ite_true,List.nil_append,List.mem_map,List.mem_reverse] at access
  obtain ⟨_,⟨⟨j,w⟩,m,rfl⟩,eq⟩:=access
  change raw.desk.s.g.block w=raw.desk.s.g.block i at eq
  obtain ⟨v,_,slot⟩:=Log.Packed.atLeg hand.thread.route hand.thread.placed m
  have lvl:raw.desk.s.g.block i=raw.desk.s.g.block j:=eq.symm.trans slot.address.symm
  have in₀:door g i=j:=(congrArg raw.desk.s.gate lvl).trans slot.input
  have par:upper g i=some v:=(congrArg raw.desk.s.prev lvl).trans slot.parent
  have exit:g.desk.s.g.role w=.plus:=(Desk.dimPlus (a:=raw.desk) (pool:=cells₀)).mpr slot.exit
  have pw:g.desk.s.prev (g.desk.s.g.block w)=some v:=(congrArg raw.desk.s.prev eq).trans par
  have dw:g.desk.s.gate (g.desk.s.g.block w)=j:=(congrArg raw.desk.s.gate eq).trans in₀
  have act:g.desk.s.Passive g.desk.shelf.axes j:=by
    rw [←dw]
    exact (opened.receives exit pw).1
  have port:=hand.layout.layout.pairFacts (hand.thread.route.member m).1
  have mem:=(Tiles.listed.mp port.1).1
  have set:x.book.sets k j=true:=(r.sites.door.reach _ mem).2
  have tab:=Scatter.agreement (pool:=rosters) (xs₀:=legs) (cells:=cells₀) (p₀:=pair.2)
    (s:=s₀) r rfl hand.paid
  have perm:g.desk.shelf.axes.Perm (Scatter.remain u x k):=tab.1
  have mi:=perm.mem_iff.mp on
  have mj:=perm.mem_iff.mp act.1
  have same:Scatter.claim u x k (s₀).offset (Scatter.remain u x k) i=
      Scatter.claim u x k (s₀).offset (Scatter.remain u x k) j:=by
    rw [tab.2]
    change number g.desk i=number g.desk j
    rw [number,ite_eq_left on,number,ite_eq_left act.1]
    exact congrArg Nat.succ lvl
  rw [Scatter.claim,ite_eq_left mi,Scatter.claim,ite_eq_left mj,ite_eq_left set] at same
  have inside:x.book.sets k i=true:=by
    by_contra no
    rw [ite_eq_right no,number,ite_eq_left (Scatter.away r mi).1] at same
    exact Log.smallerBlock (s:=s₀) _ (Scatter.away r mi).1 (Nat.succ.inj same)
  rw [ite_eq_left inside] at same
  have key:(Q).key i=(Q).key j:=Nat.add_left_cancel (Nat.succ.inj same)
  have states:(g.desk.s.g.role i=.plus ↔ (rosters ((Q).key j)).send j i) ∧
      (g.desk.s.candidate i=true ↔ (rosters ((Q).key j)).site i):=by
    change ((raw.desk.dim cells₀).s.g.role i=.plus ↔ _) ∧ _
    rw [Desk.dimPlus]
    exact ⟨(slot.states _ lvl).1,(slot.states _ lvl).2.1⟩
  have off:¬(rosters ((Q).key j)).send j j:=by
    intro q
    apply act.2.2
    change (raw.desk.dim cells₀).s.g.role j=.plus
    rw [Desk.dimPlus]
    exact (slot.states j rfl).1.mpr q
  refine ⟨inside,in₀.symm ▸ act.1,⟨w,exit,eq⟩,⟨v,par⟩,?_,?_,?_⟩
  · obtain ⟨mouth,head₀⟩:=inlet hand.thread.route hand.thread.placed
    have hg:=inletGate hand.thread.route hand.thread.placed
    have inlet₀:g.desk.s.mouth g.fork=pair.1:=mouth
    rw [inlet₀]
    constructor
    · intro z
      rw [z]
      exact ⟨hg.symm,head₀⟩
    rintro ⟨a,pr⟩
    have p₀:raw.desk.s.prev (raw.desk.s.g.block j)=some P₀:=(congrArg raw.desk.s.prev lvl.symm).trans pr
    rcases (Log.Packed.source hand.seq.1 hand.thread.placed m p₀).2 with ⟨_,same₀⟩|cross
    · exact a.trans (in₀.trans same₀)
    have t:=hand.layout.reach _ cross.1
    exact False.elim ((hand.paid.port hand.thread.arm).leader.2 (hand.paid.neg.block _ t.1 t.2))
  · change g.desk.s.g.role i=.plus ↔ _ ∧ i≠door g i ∧ ¬(cover i=true ∧ cover (door g i)=true)
    rw [in₀,states.1]
    exact sends r mi inside mj set key off
  change g.desk.s.candidate i=true ↔ (rosters ((Q).key i)).site i
  rw [key];exact states.2

#print axioms hot
end Hue
end WordAudit.Schur
