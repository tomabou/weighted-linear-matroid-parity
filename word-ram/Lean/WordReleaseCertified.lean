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


structure Certified (H Y:File b) (N:Nat) (x y:Sheet F P) (k R L:Nat) (g:Birth F P) (paid:Bool):Prop where
  decor:Chrono.Relay.Grant.Decorated Y.main N y
  aside:∀i,get Y.main .gram 8 14 i=get H.main .gram 8 14 i
  roles:Chrono.Tint.Model Y.main N y.line.desk
  routes:Chrono.Record.Data Y.main N y
  gate:Wired Y.main y.line.desk.s
  idle:∀i∈axes y,get Y.main .gram 8 16 i=bit (decide (role y i=.idle))
  const:Const Y.env
  len:atReg Y.env .terms N
  cell:atReg Y.env .ti (if paid then Chrono.slot x.book (some k) else 0 : Nat)
  bl:atReg Y.env .blocks R
  wi:atReg Y.env .width L
  digit:Y.main .digit=H.main .digit
  auxDigit:Y.aux .digit=H.aux .digit
  auxGram:Y.aux .gram=H.aux .gram
  rest:∀p,Small b p → p≠2 → p≠5 → p≠7 → p≠8 → p≠14 → p≠15 → ∀j k,get Y.main .gram p j k=get H.main .gram p j k


theorem Certified.archive (out:Certified H Y N x y k R L birth paid):ArchiveFrame H Y:=
  fun j _ i=>out.rest 13 (out.const.space.down (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) i j

theorem Certified.root (out:Certified H Y N x y k R L birth paid)
    (first:Rooted t sc u x V M m J) (d:ReadFrame J H) (old:Intact V M m V' M'):
    Rooted t sc u x V' M' (m+1) Y:=
  first.move ((d.archive out.const.space).trans out.archive) old (Nat.le_succ m)

theorem Certified.toPool (out:Certified H Y N x y k R L birth paid)
    (c:Continuation sc u x H.main N V M dec m arg)
    (focus:Bias.Focused sc u y V M dec (m+1) m):
    Pool Y sc u x y V M dec (m+1) N m arg.full:=by
  have sz:=out.const.space
  have p:=out.rest 13 (sz.down (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g:=out.rest 28 (sz.down (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a:=c.photo
  have d:Continuation sc u x Y.main N V M dec m arg:=
    ⟨c.read.transfer p,c.sender,fun i m=>(p _ _).trans (c.sig _ m),
    ⟨⟨fun i m=>(g _ _).trans (a.plus _ m),fun i m=>(g _ _).trans (a.idle _ m),
      fun i m=>(g _ _).trans (a.mark _ m),fun i m _ u v=>(g _ _).trans (a.prev i m _ u v)⟩,
      fun i m=>(g _ _).trans (a.present _ m)⟩⟩
  exact d.toPool ⟨out.decor.present,out.decor.rows,out.decor.marks,out.idle⟩ out.decor.live focus

#print axioms Certified.toPool
end WordAudit.Schur
