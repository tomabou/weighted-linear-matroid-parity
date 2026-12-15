import WordAuditBindBody
import WordAuditBindThrough
import WordClockTransientNative
import WordClockCarouselTax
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

open WordRAM.FieldCPU.Repair.Reseat (At)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter
variable {Y:File b} {limit:Nat}
local notation "num₀" => WordRAM.Native.Virtual.Feed.rows s₀ N
local notation "vv" => vector V L₀ R₀
local notation "mm" => prices M L₀ R₀


open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Grid)

open StencilPort (header)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (imageAt backPc)
variable {tab:TensorBlocks.Table}


def startBody (tab:TensorBlocks.Table) (pc:Nat):=
  pc+2+width (Transient.take (header tab))

def mountedAt (tab:TensorBlocks.Table) (pc:Nat):=
  flags ++ (emit (Transient.take (header tab)) (pc+2) ++ body tab (startBody tab pc))

theorem mountedEnd (tab:TensorBlocks.Table) (pc:Nat):
    pc+(mountedAt tab pc).length=outputPc tab (startBody tab pc):=by
  simp only [mountedAt,List.length_append,←Nat.add_assoc,widthFlags,WordAudit.Foreign.Weave.span]
  exact bodyLength tab _

theorem mount (loc:At pc (mountedAt tab pc) prog)
    (cap:Small b (pc+(mountedAt tab pc).length)):
    Lines b pc flags prog ∧
    Lines b (pc+2) (emit (Transient.take (header tab)) (pc+2)) prog ∧
    Placement b tab (startBody tab pc) prog:=by
  unfold mountedAt at loc cap
  obtain ⟨a,d⟩:=loc.split widthFlags
  obtain ⟨b₀,c⟩:=d.split (WordAudit.Foreign.Weave.span ..)
  simp only [List.length_append,←Nat.add_assoc,widthFlags,WordAudit.Foreign.Weave.span] at cap
  exact ⟨a.lines widthFlags (cap.down (by omega)),
    b₀.lines (WordAudit.Foreign.Weave.span ..) (cap.down (by omega)),placeBody c cap⟩

open PortBill (physical)
theorem budget (v:Input F P) (x:Sheet F P) (r w:Nat):
    let n:=physical v.n
    Large.costBound v r w + 2 + Transient.cost n +
      due x r w (grand v) n + Transient.cost n ≤ Carousel.calendar v x r w:=by
  dsimp only
  unfold due gridBill enterCost closeBill price tariff Transient.cost Carousel.calendar
  dsimp only
  omega
#print axioms mount
#print axioms budget
end WordAudit.Clock.Bind
