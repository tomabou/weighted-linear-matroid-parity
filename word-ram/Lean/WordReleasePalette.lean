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
open Chrono (readAt)
open Chrono.Tint (iteE andE notE eq Figure)
open Chrono.Double (read)
open Ingest (inc)
def gateE:=read 19 (readAt 0)
def prevE:=read 4 (readAt 0)
def equalE:=eq (.reg .inner) gateE
def apartE:=notE (andE (readAt 22) (read 22 gateE))
def wakingE:=andE siteE (andE (notE equalE) apartE)
def mouthE:=andE equalE (eq prevE (.reg .blk))
def closedE:=andE siteE (notE mouthE)
def sideE (paid plus:Bool):Expr:=
  let fresh:=if paid && !plus then eq (.reg .inner) (inc .tj) else .zero
  let hot:=if paid then closedE else if plus then wakingE else siteE
  let past:=if plus then readAt 15 else readAt 17
  Expr.test (readAt 0) fresh (iteE Chrono.Double.test hot (iteE memberE .zero past))
def form (paid:Bool):Figure:=⟨sideE paid true,sideE paid false,idleE⟩
def colorCmd (paid:Bool):WordRAM.Cmd:=.both Chrono.Relay.Dye.prepare (form paid).op
theorem budget (paid:Bool):(form paid).rate≤18000:=by cases paid<;>decide
end Hue

open Alarm.TriggerBit (keep replay)
open Chrono.Relay.Wing (dimRun bright)
def tinted (paid:Bool):List Native.Code:=replay++[.execute false (Hue.colorCmd paid)]
def coldRow (pos:Nat):List Native.Code:=tinted false++Alarm.TriggerBit.keep++dimRun (pos+38)
def hotRow:List Native.Code:=tinted true++bright++[.execute false Chrono.Record.cmd]
def commitFlags (pos:Nat):List Native.Code:=coldRow pos++hotRow
def splitFlagsFront (front:List Native.Code) (t:Table):List Native.Code:=
  beforeBranch front t++branch (rawExit front t+21+16)
def finishFlagsCode (front back:List Native.Code) (t:Table):List Native.Code:=
  splitFlagsFront front t++commitFlags (rawExit front t+21)++back
def afterFlags (front:List Native.Code) (t:Table):Nat:=rawExit front t+21+38
theorem splitFlagsLength (front:List Native.Code) (t:Table):
    (splitFlagsFront front t).length=rawExit front t+21:=by
  rw [splitFlagsFront,List.length_append,beforeLength];rfl
theorem afterFlags_length (front:List Native.Code) (t:Table):
    (finishFlagsCode front [] t).length=afterFlags front t:=by
  rw [finishFlagsCode,List.append_nil,List.length_append,splitFlagsLength];rfl
#print axioms Hue.budget
end WordAudit.Schur
