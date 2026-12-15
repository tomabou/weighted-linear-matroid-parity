import WordAuditBindGrid
import WordAuditBindWired
import WordAuditBindLit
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

def deckPc (t:TensorBlocks.Table) (p:Nat):=p+width (start (header t))
def sweepPc (t:TensorBlocks.Table) (p:Nat):=deckPc t p+28
def gridPc (t:TensorBlocks.Table) (p:Nat):=Carousel.nextPc (sweepPc t p) (header t) 4
def treePc (t:TensorBlocks.Table) (p:Nat):=done (sweepPc t p) (header t)
def outputPc (t:TensorBlocks.Table) (p:Nat):=backPc t (treePc t p)+12

structure Placement (b:Nat) (tab:TensorBlocks.Table) (pc:Nat) (prog:List Code):Prop where
  openAt:Lines b pc (emit (start (header tab)) pc) prog
  deck:Lines b (deckPc tab pc) (Deck.code (deckPc tab pc)) prog
  lanes:At (sweepPc tab pc) (Carousel.tape (sweepPc tab pc) (header tab) 4) prog
  slots:At (gridPc tab pc) (Carousel.sheet (gridPc tab pc) (header tab)) prog
  wire:At (treePc tab pc) (imageAt tab (treePc tab pc)) prog
  endAt:Lines b (treePc tab pc+1093) (emit (finish (header tab)) (treePc tab pc+1093)) prog
  close:Lines b (backPc tab (treePc tab pc)) (Deck.Back.code (backPc tab (treePc tab pc))) prog
  lanesCap:Small b (gridPc tab pc)
  slotsCap:Small b (treePc tab pc)
  wireCap:Small b (treePc tab pc+1093)

def middle (tab:TensorBlocks.Table) (p:Nat):List Code:=
  let pc:=p+2
  flags++(emit (start (header tab)) pc++(Deck.code (deckPc tab pc)++
  (Carousel.tape (sweepPc tab pc) (header tab) 4++(Carousel.sheet (gridPc tab pc) (header tab)++
  (imageAt tab (treePc tab pc)++(emit (finish (header tab)) (treePc tab pc+1093)++
    Deck.Back.code (backPc tab (treePc tab pc))))))))


theorem deckSize (p:Nat):(Deck.code p).length=28:=rfl
theorem backSize (p:Nat):(Deck.Back.code p).length=12:=rfl
theorem widthFlags:flags.length=2:=rfl

theorem middleLength (tab:TensorBlocks.Table) (p:Nat):
    p+(middle tab p).length=outputPc tab (p+2):=by
  simp only [middle,List.length_append,←Nat.add_assoc,widthFlags,WordAudit.Foreign.Weave.span,deckSize,
    backSize,WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder.length]
  change sweepPc tab (p+2)+(Carousel.tape (sweepPc tab (p+2)) (header tab) 4).length+_+_+_+_=_
  rw [Carousel.endpoint]
  rfl

theorem placed (loc:At pc (middle tab pc) prog)
    (endCap:Small b (pc+(middle tab pc).length)):
    Lines b pc flags prog ∧ Placement b tab (pc+2) prog:=by
  rw [middleLength] at endCap
  unfold middle at loc
  obtain ⟨a,b₀⟩:=loc.split widthFlags
  obtain ⟨b₁,c₀⟩:=b₀.split (WordAudit.Foreign.Weave.span ..)
  obtain ⟨c,d₀⟩:=c₀.split (deckSize _)
  obtain ⟨d,e₀⟩:=d₀.split (n:=(Carousel.tape (sweepPc tab (pc+2)) (header tab) 4).length) rfl
  change At (sweepPc tab (pc+2)+(Carousel.tape (sweepPc tab (pc+2)) (header tab) 4).length) _ _ at e₀
  rw [Carousel.endpoint] at e₀
  obtain ⟨e,f₀⟩:=e₀.split (n:=(Carousel.sheet (gridPc tab (pc+2)) (header tab)).length) rfl
  obtain ⟨f,g₀⟩:=f₀.split (WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder.length ..)
  obtain ⟨g,i⟩:=g₀.split (WordAudit.Foreign.Weave.span ..)
  have ht:gridPc tab (pc+2)≤treePc tab (pc+2):=Nat.le_add_right _ _
  have hs:sweepPc tab (pc+2)≤gridPc tab (pc+2):=by
    unfold gridPc;rw [←Carousel.endpoint];omega
  have hm:treePc tab (pc+2)+1093≤backPc tab (treePc tab (pc+2)):=Nat.le_add_right _ _
  have hs₂:pc+2+width (start (header tab))+28≤gridPc tab (pc+2):=hs
  unfold outputPc at endCap
  exact ⟨a.lines widthFlags (endCap.down (by omega)),
    b₁.lines (WordAudit.Foreign.Weave.span ..) (endCap.down (by omega)),c.lines (deckSize _) (endCap.down (by omega)),
    d,e,f,g.lines (WordAudit.Foreign.Weave.span ..) (endCap.down (show backPc tab (treePc tab (pc+2))≤_ by omega)),
    i.lines (backSize _) endCap,endCap.down (by omega),endCap.down (by omega),endCap.down (by omega)⟩
#print axioms placed
end WordAudit.Clock.Bind
