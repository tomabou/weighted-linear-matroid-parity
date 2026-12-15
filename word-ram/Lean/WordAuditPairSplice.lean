import WordAuditPairSite
import WordAuditPairTransport
import WordAuditPairTip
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
variable {x y:Ctrl F P} {t:Table} {b f n ret W D:Nat}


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
  {xs:Legs} {G:ParityBR.Graph Nat} {out:Book P} {M:Nat→Nat}



open WordAudit.Pairs
open WordAudit.Pairs.Build (Half Aim Frame)

open PortChart.Exit.Doorway.Resident (quotation)

def prelude (front:List Native.Code) (tab:Table):List Native.Code:=
  Reply.attach front [] tab

theorem prelude_length (front:List Native.Code) (tab:Table):
    (prelude front tab).length=Reply.start front tab+7:=by
  simp [prelude,Reply.start,Reply.attach,Mating.link,Mating.place,PeelMachine.length,
    show ∀z,(Reply.code z).length=7 from fun _=>rfl,Nat.add_assoc]

def receiver (front back:List Native.Code) (tab:Table):List Native.Code:=
  onBoard tab (prelude front tab) back

def rest (front back:List Native.Code) (tab:Table):List Native.Code:=
  let A:=prelude front tab
  let pc:=resumeAt tab A.length
  send A.length++ChartNative.body (sense tab) (A++send A.length).length++
    (.ordinary (.jump pc))::(finish 1++back)

theorem splice (front back:List Native.Code) (tab:Table):
    receiver front back tab=Reply.attach front (rest front back tab) tab:=by
  simp only [receiver,onBoard,chart,ChartNative.code,rest,prelude,Reply.attach,Mating.link,
    List.append_assoc,List.append_nil]

def endAt (front:List Native.Code) (tab:Table):Nat:=resumeAt tab (prelude front tab).length+11

#print axioms splice
end WordAudit.Schur
