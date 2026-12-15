import WordClockTemplateSlice
namespace WordRAM.FieldCPU
open Lean.Grind Ordinary Native ParityCode ParityPrice ForestLine.Executable
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative WordRelative.Source
open PortController (grand)
open PortBill (physical)
open FiveBound (width)
open FiveStore (Op)
open WordOrbit.Address (advance fresh)
open RollKernel (Recipe)
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f k top allowance renew j reads : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {weights : Ix b→ Word b} {prog : List Code}
  {S T : FiveStore.Store F} {es : List (Op F)} {name : Nat→Nat}
  {a : Recipe .rect (2*k) (4*k+1)} {tab : TensorBlocks.Table}
  {x y : Sheet F P} {D E : PortLedger.Record} {v : Ready sc u x}
  {g : Bill} {r : WordAudit.Tick F P} {m : Slip} {δ : ParityPrice.Lex P}
  {s : Machine b f} {inv : Invoice F P} {ls : List (Invoice F P)} {c : Cursor sc u}


variable {L : Layout F P b f} {tax : Nat}





open FiveIndexCost (depth)

variable {R w : Nat}



namespace Repair
open WordClockMin (task pair)
open WordAudit.Clock.Heap (Route Sound Touched Isolated Replaced fromLeaf owner words headKey item)
open WordAudit.Clock.Cap (Engine)
open WordRAM.Native.Probe (index)
open WordClockTrace (Key path repair)
open FiveScanTree (Tree pop Good model)
open FiveScan (walk earlier lookup Listed)

variable {post ret:Machine b f→Prop} {pc q start stop base len N n h d : Nat}
  {σ τ : State b f} {H : File b} {V:Store} {M:Nat→Int} {K:Nat} {dec:Coord→Option Nat}

variable {t:Bank x} {inv:Bank x→Machine b f→Prop}
  {out:Option Key→Machine b f→Prop}



open Native.Consult (Header Display Saved first second orientedCell testCell exitPC reloaded reload)
open RollCode (Tape pack)
open Native.Probe (Lines oriented)
open StencilRelink (Buffer Frame)
variable {B:Ctrl F P} {X Y:Tape F} {D₀ retPc miss gate done p i :Nat}


namespace Reseat
open StencilCode ParityMachine
open RollCode (setI)
variable {Z:Tape F} {v₁ v₂ p₀ rPtr stopPtr color:Nat}


variable {t:TensorBlocks.Table} {u₀:Nat}

open WordAudit.Clock (Cycle.Array Cycle.loc Cuts.pop)
open WordAudit.Clock
variable {names colorAt J:Nat→Nat} {xs:List Nat} {slot cut endAt win fail line arg:Nat}


variable {old:State b f}

variable {I:InputROM b f}



open Native.Alarm (Quote Ground Label ReadyClock)
open WordClockMin (role hgt o both)
open WordClockJump (active)
variable {sender:Nat} {lane side:Bool}



open WordAudit.Clock.Heap (Pins)
variable {tree:Bank x}


variable {g₀:Key}

open FiveScanFast (eventTree)
open WordAudit.Clock.Heap.Seed (Wired firstNode)
variable {pre tail:List Code} {z:Nat}

open WordAudit.Clock.Heap (mutableRoot)
variable {i' j' p' n' :Nat}
variable {s₀ s₁:FiveScanFast.Lane (task x)}

variable {v₀ v₃:Datum x} {υ:State b f}

open StencilPort (header)
variable {fuel:Nat} {H₀ H₁:File b}

namespace SeedStage
variable {r:Bool} {parent dest fromPc nextPc:Nat}
open FiveScanFast (step)

namespace Full
variable {source:Nat→Nat}

open WordAudit.Clock.Agenda (Card pointer aliasOf)
open WordAudit.Clock.Agenda.Gap (cache offset label)
open WordAudit.Clock.Agenda.Gap.Pull (ReadyAt intact)
open Native.Low32.Deck (flag)
open Pane (address)
variable {shift:Nat}

open Native.Virtual (vector prices)
open Native.Virtual.Feed (Quoted rows)
variable {A:Native.Virtual.Feed.Map} {L₀ R₀:Nat→Nat} {m r₀ w₀:Nat}

open FiveScanTree (build join)
variable {jobs₀:List (Lane x)}
namespace Preorder


open Template (Stage Pointers shielded)
open WordAudit.Foreign.Weave (Capped)
variable {u₀ v₄ donePC root nilPC lowPC highPC prevPC backPC rPC leafPC:Nat}

def entryPC (pc:Nat) (r:Bool):=if r then pc+134 else pc+201
def roll (pc stop:Nat):List Code:=
  Template.core pc stop (pc+120) ++
    (Template.split (pc+123) (pc+134) (pc+201) ++
      (Burst.code 20 (Template.land (pc+268) 0) Burst.emptyLeaf ++
        (leafImage (pc+134) (pc+268) true ++
          (leafImage (pc+201) (pc+268) false ++ Template.retire pc (pc+268)))))

theorem coreSize (pc stop leaf:Nat):(Template.core pc stop leaf).length=120:=by
  simp only [Template.core,List.length_append,WordAudit.Foreign.Weave.span,
    Template.br,Template.jump,List.length_nil,List.length_cons]
  decide
theorem backSize (pc start:Nat):(Template.retire pc start).length=10:=by
  simp only [Template.retire,List.length_append,WordAudit.Foreign.Weave.span,
    Template.jump,List.length_nil,List.length_cons]
  decide
theorem bytes (pc stop:Nat):(roll pc stop).length=278:=by
  simp only [roll,List.length_append,coreSize,backSize]
  rfl

structure CodeAt (b pc stop:Nat) (prog:List Code) : Prop where
  core:Template.Core b pc stop (pc+120) prog
  leaf:Lines b (pc+120) (Template.split (pc+123) (pc+134) (pc+201)) prog
  nil:Lines b (pc+123) (Burst.code 20 (Template.land (pc+268) 0) Burst.emptyLeaf) prog
  active:∀r,At (entryPC pc r) (leafImage (entryPC pc r) (pc+268) r) prog
  tail:Lines b (pc+268) (Template.retire pc (pc+268)) prog
  endPC:Small b (pc+278)
  exit:Small b stop

theorem link (code:At pc (roll pc stop) prog) (cap:Small b (pc+278)) (exit:Small b stop):
    CodeAt b pc stop prog:=by
  unfold roll at code
  obtain ⟨start,m⟩:=code.split (coreSize _ _ _)
  obtain ⟨l,m⟩:=m.split (n:=3) rfl
  obtain ⟨e,m⟩:=m.split (n:=11) rfl
  obtain ⟨y,m⟩:=m.split (n:=67) rfl
  obtain ⟨n,r⟩:=m.split (n:=67) rfl
  refine ⟨Template.splitCore (start.lines (coreSize _ _ _) (cap.down (by omega))),
    l.lines (n:=3) rfl (cap.down (by omega)),e.lines (n:=11) rfl (cap.down (by omega)),
    ?_,r.lines (backSize _ _) cap,cap,exit⟩
  intro k
  cases k
  · exact n
  exact y

#print axioms link
#print axioms bytes
end Preorder
end Full
end SeedStage
end Reseat
end Repair
end WordRAM.FieldCPU
