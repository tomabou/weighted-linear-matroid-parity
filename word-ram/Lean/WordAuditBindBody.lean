import WordAuditBindPlace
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

def body (tab:TensorBlocks.Table) (pc:Nat):List Code:=
  emit (start (header tab)) pc++(Deck.code (deckPc tab pc)++
  (Carousel.tape (sweepPc tab pc) (header tab) 4++(Carousel.sheet (gridPc tab pc) (header tab)++
  (imageAt tab (treePc tab pc)++(emit (finish (header tab)) (treePc tab pc+1093)++
    Deck.Back.code (backPc tab (treePc tab pc)))))))


theorem bodyLength (tab:TensorBlocks.Table) (p:Nat):
    p+(body tab p).length=outputPc tab p:=by
  simp only [body,List.length_append,←Nat.add_assoc,WordAudit.Foreign.Weave.span,deckSize,
    backSize,WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder.length]
  change sweepPc tab p+(Carousel.tape (sweepPc tab p) (header tab) 4).length+_+_+_+_=_
  rw [Carousel.endpoint]
  rfl

theorem placeBody (loc:At pc (body tab pc) prog)
    (endCap:Small b (pc+(body tab pc).length)):
    Placement b tab pc prog:=by
  rw [bodyLength] at endCap
  unfold body at loc
  obtain ⟨b₁,c₀⟩:=loc.split (WordAudit.Foreign.Weave.span ..)
  obtain ⟨c,d₀⟩:=c₀.split (deckSize _)
  obtain ⟨d,e₀⟩:=d₀.split (n:=(Carousel.tape (sweepPc tab pc) (header tab) 4).length) rfl
  change At (sweepPc tab pc+(Carousel.tape (sweepPc tab pc) (header tab) 4).length) _ _ at e₀
  rw [Carousel.endpoint] at e₀
  obtain ⟨e,f₀⟩:=e₀.split (n:=(Carousel.sheet (gridPc tab pc) (header tab)).length) rfl
  obtain ⟨f,g₀⟩:=f₀.split (WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder.length ..)
  obtain ⟨g,i⟩:=g₀.split (WordAudit.Foreign.Weave.span ..)
  have ht:gridPc tab pc≤treePc tab pc:=Nat.le_add_right _ _
  have hs:sweepPc tab pc≤gridPc tab pc:=by
    unfold gridPc;rw [←Carousel.endpoint];omega
  have hm:treePc tab pc+1093≤backPc tab (treePc tab pc):=Nat.le_add_right _ _
  have hs₂:pc+width (start (header tab))+28≤gridPc tab pc:=hs
  unfold outputPc at endCap
  exact ⟨b₁.lines (WordAudit.Foreign.Weave.span ..) (endCap.down (by omega)),c.lines (deckSize _) (endCap.down (by omega)),
    d,e,f,g.lines (WordAudit.Foreign.Weave.span ..) (endCap.down (show backPc tab (treePc tab pc)≤_ by omega)),
    i.lines (backSize _) endCap,endCap.down (by omega),endCap.down (by omega),endCap.down (by omega)⟩
#print axioms placeBody
end WordAudit.Clock.Bind
