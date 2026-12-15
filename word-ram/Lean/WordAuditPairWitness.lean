import WordAuditPairBridge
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
local notation "cut" => List.length (prelude front t)
local notation "amt" => quotation t nn W (List.length (Tiles.units Q))
local notation "image₀" => receiver front back t


local notation "P₀" => parent X₀ x.book k
local notation "G₀" => gate X₀ x.book k
local notation "J₀" => Tiles.mate Q (Tiles.t Q)
local notation "exitPC" => endAt front t

variable {ticket:Pocket F P}

theorem witnessed (r:Realized sc u x k tx) (a:Aim A X₀ name nn)
    (low:2≤nn) (c:Const H.env) (dst:index σ 26=idx) (last:index σ 19=nn)
    (half:Half A H.main nn X₀ name Q l.offset) (fr:Frame A H.main)
    (vis:Present A nn X₀ x.book k name) (old:tracks A 0 nn (number (X₀).desk))
    (le:Tab≤D) (pos:idx=D+60*nn) (high:idx+2*nn≤U.ix (Tab+1))
    (shown:Shown C ctrl t nn D U σ n) (buf:Buffer t S nn W D U)
    (cap:nn≤64*W*W) (model:WordField.Model X₀ name top S)
    (size:(X₀).desk.shelf.axes.length≤32*u.n) (hp:0<u.n) (ceil:top≤nn)

    (space:Small b (n+amt+price t W)) (fit:exitPC≤n)
    (pre:Start image₀ u (pack ctrl U (front.length+24)) n)
    (same:l.desk=(X₀).desk)
    (event:RoundState.Trigger r.pre.state δ)
    (open₀:RoundState.Release r.pre.state l δ t' d' k ticket):
    let a₀:=r.pre.state.mounted.st
    let B:=a₀.shiftBoard δ
    let pool:=Station.splitPool u x.book k x.routes
    let p:=(BoardCalendar.orient B k P₀ G₀ J₀ r.sites.mem).2
    let xs:=BoardCalendar.itinerary Q B k G₀ P₀ r.sites.mem
    let cells:=Station.dictionary X₀ x.book k Q pool
    let Z:=((l.before B δ).openArm B k r.sites.mem δ Q pool P₀ p xs).shade cells
    ticket.result.front.desk.s=(if Log.mustFold Z.desk p P₀
      then (Z.fold (conduit P₀ xs) t' d').desk.s else Z.desk.s) ∧
    ∃ (y:Ctrl F P) (Y:File b) (q₀ j:Nat),
      Native.Run C (env C u weights) image₀ (atPC σ H front.length)
        (.step (state C Y (jump y exitPC))) q₀ ∧
      q₀≤amt+price t W+1558*nn+6114 ∧ j≤amt ∧
      Start image₀ u (jump y exitPC) (n+j+price t W) ∧ Buffer t S nn W D (tape y) ∧
      (∀i,Small b i→Tab≤i→(i<idx ∨ idx+2*nn≤i)→y.index i=index σ i) ∧
      (∀i,3≤i→i<y.index 2→y.field i=U.mem i) ∧ Const Y.env ∧ Y.aux=H.aux ∧
      Chrono.Relay.Live Y.main nn Z.desk.s ∧ Wired Y.main Z.desk.s:=by
  have rule:=open₀.releasedCascade event same
  let a₀:=r.pre.state.mounted.st
  let B:=a₀.shiftBoard δ
  let pool₀:=Station.splitPool u x.book k x.routes
  let pair:=BoardCalendar.orient B k P₀ G₀ J₀ r.sites.mem
  let xs₀:=BoardCalendar.itinerary Q B k G₀ P₀ r.sites.mem
  let cells₀:=Station.dictionary X₀ x.book k Q pool₀
  let G₁:=(x.book.tick (X₀).desk (X₀).mark δ).wires ((X₀).desk.bump δ)
  have hand:Station.Cascade (l.before B δ) B k G₀ P₀ r.sites.mem sc δ Q pool₀ pair.1 pair.2
      xs₀ cells₀ G₁ t' d' ticket.result.front.desk.s:=rule
  exact ⟨hand.post,bridge (front:=front) (back:=back) (weights:=weights) (l:=l) r a low c
    dst last half fr vis old le pos high shown buf cap model size hp ceil space fit pre same rfl hand⟩

#print axioms witnessed
end WordAudit.Schur
