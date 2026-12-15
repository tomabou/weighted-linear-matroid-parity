
import WordClockDepot
import WordClockMetered
import WordClockCursor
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
variable {initial sweep back cur:Nat}
theorem Depot.run (first:WordAudit.Clock.Heap.Seed.Route b initial sweep back stop prog)
    (L:WordAudit.Clock.Heap.Route b start pc q stop prog)
    (h:Depot a C u prog S sc x dec N R w K V M base start stop gate done retPc miss cur win fail inv out)
    (regs:σ.pc.val=initial ∧ index σ 8=firstNode (eventTree (task x)) base 0 ∧ index σ 2=0)
    (engine:Engine sc u H dec K N R w V M)
    (wired:Wired sc u x dec N V M (pair sc x) σ (eventTree (task x)) base 0 0)
    (control:∀τ Y, Touched σ τ base (words (eventTree (task x)))→τ.pc.val=stop→index τ 8=0→
      Engine sc u Y dec K N R w V M → Scratch.Clean H Y →
      WordAudit.Clock.Heap.Pins σ τ (eventTree (task x)) base → inv (eventTree (task x)) ⟨τ,Y⟩) :
    ∃ τ j,Run C (env C u weights) prog ⟨σ,H⟩ (.step τ) j ∧
      out (FiveScan.run (task x)).winner τ ∧
      j≤seedCost x R w+effort x R w+FiveScan.reads (task x)*inspect a u.n := by
  exact seeded first L h.service regs engine wired control

theorem Depot.spend (first:WordAudit.Clock.Heap.Seed.Route b initial sweep back stop prog)
    (L:WordAudit.Clock.Heap.Route b start pc q stop prog)
    (h:Depot a C u prog S sc x dec N R w K V M base start stop gate done retPc miss cur win fail inv out)
    (regs:σ.pc.val=initial ∧ index σ 8=firstNode (eventTree (task x)) base 0 ∧ index σ 2=0)
    (engine:Engine sc u H dec K N R w V M)
    (wired:Wired sc u x dec N V M (pair sc x) σ (eventTree (task x)) base 0 0)
    (control:∀τ Y, Touched σ τ base (words (eventTree (task x)))→τ.pc.val=stop→index τ 8=0→
      Engine sc u Y dec K N R w V M → Scratch.Clean H Y →
      WordAudit.Clock.Heap.Pins σ τ (eventTree (task x)) base → inv (eventTree (task x)) ⟨τ,Y⟩)
    (next:∀ τ,out (FiveScan.run (task x)).winner τ→
      PackedDriver a C u weights prog post S es j τ reads d) :

    PackedDriver a C u weights prog post S es j ⟨σ,H⟩ (FiveScan.reads (task x)+reads)
      (seedCost x R w+effort x R w+d) := by
  exact (seeded first L h.service regs engine wired control).packed next

#print axioms Depot.run
#print axioms Depot.spend
end Reseat
end Repair
end WordRAM.FieldCPU
