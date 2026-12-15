import WordAuditBindWorld
import WordFieldCapHold
import WordFieldDimension
namespace WordAudit.Clock.Bind
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6500
variable {b f pc n D N i j k:Nat} {s t u:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}


open WordRAM.Native.Low32
open WordBootAuxCPU (atPC)
open Lean.Grind ForestLine.Executable ParityCode
variable {h:Nat} {P:Type} [IntModule P] [LE P] [DecidableLE P] {r:Frontline F P}
  {U:File b} {δ α β:State b f} {name:Nat→Nat} 


open Agenda (shift)
open WordRAM.Native.Low32.Deck (Given Result Colors)
open Pane (address)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]



variable {m:Nat}

open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open WordClockMin (task)
open Agenda Agenda.Shelf
open RollCode (Tape)
open PortChart.Exit PortChart.Exit.RoundState.Rotor
variable {X:Tape F} {x:Sheet F P} {g:Nat}


open Agenda.Carousel
open WordRAM.FieldCPU
open WordRAM.Native.Alarm (ReadyClock)
open PortController (grand)
open ParityPrice
open Native.Virtual.Feed (Quoted rows)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter (Large.receipt)
open Native.Virtual (vector prices)
variable {V:Store} {M:Nat→Int} {K l t₀ w h₀:Nat} {L₀ R₀:Nat→Nat}
  {u₀:Input F P} {sc:Scalars P} {A:Virtual.Feed.Map} {mapping:Coord→Option Nat} {H₀:File b}
local notation "s₀" => Agenda.shift D N

open Native.Low32.Salary.Roster.Journal.Meter.Large (Held)
open WordRAM.FieldCPU.Trie (rootAt)
open StencilPort (header)
open StencilStartup (directory)
open PortBill (physical)
variable {tab:TensorBlocks.Table} {c:Ctrl F P}
local notation "D₃" => directory tab (Input.n u₀)
local notation "N₃" => physical (Input.n u₀)

theorem Archive.ofHeld (a:Held tab N₃ X δ c C)
    (hi:Small b (D₃+103*N₃))
    (lo:0<grand u₀) (narrow:32*grand u₀≤N₃)
    (ptr:X.ix (header tab+5)+N₃=D₃) (num:X.ix 1=N₃) (sz:X.ix (header tab)=N₃)
    (even:u₀.m%2=0) (kept₀:Seal.kept D₃ N₃ u₀ X):
    Archive δ (header tab) D₃ N₃ (grand u₀):=by
  have d:header tab≤D₃:=by unfold directory;omega
  have l:rootAt (header tab) N₃=D₃+96*N₃:=by unfold rootAt directory physical;omega
  refine ⟨?_,?_,?_,u₀.g,u₀.m/2,?_,?_,?_,?_⟩
  · rw [a.keep _ (hi.down (by omega)) (by omega)]
    exact ptr
  · exact (a.keep _ (hi.down (by omega)) (by omega)).trans sz
  · exact (a.keep _ (hi.down (by omega)) (by omega)).trans num
  · exact (a.keep _ (hi.down (by omega)) (by omega)).trans kept₀.1
  · exact (a.keep _ (hi.down (by omega)) (by omega)).trans kept₀.2
  · unfold grand at narrow;omega
  unfold grand ParityPriceDigits.count;omega

#print axioms Archive.ofHeld
end WordAudit.Clock.Bind
