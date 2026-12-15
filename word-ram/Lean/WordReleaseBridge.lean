import WordReleaseSeal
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


namespace Hue
open Dormant
open WordOrbit.Stamp.Color (Tags read)
local notation "rosters" => Station.splitPool u x.book k x.routes
local notation "cover" => Nest.shield x.book k x.book.cs

open Chrono (readAt)
open Chrono.Tint.Station (access)
open Chrono.Tint (Model UpTo First Second)
open Chrono.Relay.Dye (Guard)
open Chrono.Relay.Grant (Decorated)
open Chrono.Relay.Wing (Enrolled)
open WordOrbit.Stamp (rest)
open Chrono.Record (Data saved)
variable {Z:File b} {o₀:Mem b} {a₁:Nat}

open WordOrbit.Stamp.Snapshot (loss)
open WordRelative.Source (Reach)
open Chrono.Relay.Wing (dimRun bright)
theorem bothAt (front back:List Native.Code) (room:Small b (front.length+37))
    (r:Realized sc u x k tx)
    (event:RoundState.Trigger r.pre.state δ)
    (old:RoundState.Release r.pre.state s₀ δ a₀ (a₀+1) k ticket)
    (book:y.book=ticket.result.book) (line:y.line=ticket.result.front)
    (held:Holds H.env nn P₀ (wayPoint r δ).2 a₀ k) (br:atReg H.env .blocks R) (bw:atReg H.env .width L)
    (low:2≤nn) (sp:Small b (nn+2)) (d:PaintData H.main u x k nn)
    (live:∀i∈axes x.pre,i<nn)
    (base:Panel H.main nn u x.book (some k) (plan r δ))
    (prior:Model H.main nn (X₀).desk) (roster:Placed H.main x)
    (gate₀:Wired H.main (plan r δ).desk.s)
    (step:Debit ac de y ed bill) (tr:Tracked u x de) (en:Enabled t sc u x) (src:ac.step=some y)
    (paidCount:bill.releases=1)
    (side:get H.main .gram 8 14 P₀=if P₀∈(plan r δ).desk.shelf.rows then 0 else 1):
    ∃Y fee,Native.Run C I (front++commitFlags front.length++back)
      (atPC σ H (if ticket.result.spent then front.length+16 else front.length))
      (.step (atPC σ Y (front.length+38))) fee ∧
      fee≤23003*nn+554+409*y.book.cs.length ∧
      Certified H Y nn x y k R L (plan r δ) ticket.result.spent:=by
  have post:=(en.move src).reached
  obtain ⟨onPay,onSave,_,U₀,valid,tree⟩:=planned r event old live book
  have key:loss x bill=some k:=by
    rw [WordOrbit.Stamp.Snapshot.loss,paidCount,ite_eq_right (by decide)]
    exact old.selected
  have eq:=resultDesk r old line
  have sn:=sp.down (show nn+1≤nn+2 by omega)
  cases choice:ticket.result.spent with
  | false=>
    let f:=front++tinted false
    have len:f.length=front.length+5:=by unfold f;rw [List.length_append];rfl
    obtain ⟨J,q,run,cost,p⟩:=tintedAt (C:=C) (I:=I) (σ:=σ) front
      (Alarm.TriggerBit.keep++dimRun (front.length+38)++hotRow++back) (room.down (by omega)) r
      event old book line held br bw low sn d live base prior roster gate₀
    rw [choice] at run eq
    obtain ⟨Y,v,go,le,out⟩:=dimAt (C:=C) (I:=I) (σ:=σ) f (hotRow++back)
      (front.length+38) (room.down (by omega)) p step tr en.legal en.reached post key (onSave choice) eq
    rw [len] at go
    simp only [commitFlags,coldRow,f,List.append_assoc] at run go ⊢
    exact ⟨Y,_,run.append go,by omega,out⟩
  | true=>
    let f:=front++coldRow front.length
    let f₂:=f++tinted true
    have len:f.length=front.length+16:=by unfold f;rw [List.length_append];rfl
    have len₂:f₂.length=front.length+21:=by unfold f₂;rw [List.length_append,len];rfl
    obtain ⟨J,q,run,cost,p⟩:=tintedAt (C:=C) (I:=I) (σ:=σ) f
      (bright++[.execute false Chrono.Record.cmd]++back) (room.down (by omega)) r
      event old book line held br bw low sn d live base prior roster gate₀
    rw [choice,len] at run
    rw [choice] at eq
    have ub:a₀≤nn:=WordOrbit.Packed.spare live
    have tip:Small b ((plan r δ).tip+2):=sp.down (show a₀+2≤nn+2 by omega)
    obtain ⟨Y,v,go,le,out⟩:=brightAt (C:=C) (I:=I) (σ:=σ) f₂ back
      (room.down (by omega)) p step tr en.legal en.reached post key (onPay choice) eq sn rfl side
      tip valid tree (planFold r U₀ valid tree)
    rw [len₂] at go
    simp only [commitFlags,hotRow,f₂,f,List.append_assoc] at run go ⊢
    exact ⟨Y,_,run.append go,by omega,out⟩
#print axioms bothAt
end Hue
end WordAudit.Schur
