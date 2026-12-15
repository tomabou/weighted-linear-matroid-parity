import WordClockCampus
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

variable {rows hitPc:Nat} {lhs rhs:Nat→Nat}


open Native.Low32.Salary.Roster.Journal.Meter
open WordClockMin (bid)
variable {dest alt:Nat}


open Fine (schedule missFee)
variable {extra:List Code}

theorem Dock.shared
    (h:Dock a C u prog S B X sc x dec N R w K (Virtual.vector V lhs rhs)
      (Virtual.prices M lhs rhs) name top base len D₀ pc (pc+9) n σ H)
    (loc:Campus.Location a b pc done alt prog extra) (finish:done+16≤n) (final:alt≤n)
    (reg:Virtual.StateOf H V M rows R w K lhs rhs N) (hit:atReg H.env .hit rows)
    (lo:31<base) (ok:Ready sc u x)
    (stamp:Large.receipt sc u x σ dec N (Virtual.vector V lhs rhs) (Virtual.prices M lhs rhs)):
    ∃ s k,Run C (env C u weights) prog ⟨σ,H⟩ (.step s) k ∧ k≤jobFee a u x R w ∧
      (∃ G,Scratch.Clean H G ∧ Dispatch sc u x G s dec N rows R w K V M lhs rhs done alt) ∧
      Scratch.Clean H s.file ∧ Virtual.StateOf s.file V M rows R w K lhs rhs N ∧
      atReg s.file.env .hit rows ∧
      ClockHome a C u prog S B base len D₀ (reserve a u (seedHeap x) (n+8)+k) σ s.cpu:=by
  obtain ⟨pre,tail,start,text⟩:=loc.joined
  exact h.dispatch loc.park start text loc.cap loc.jump loc.way finish final reg hit lo ok stamp

theorem Dock.priced
    (h:Dock a C u prog S B X sc x.pre dec N R w K (Virtual.vector V lhs rhs)
      (Virtual.prices M lhs rhs) name top base len D₀ pc (pc+9) n σ H)
    (loc:Campus.Location a b pc done alt prog extra) (finish:done+16≤n) (final:alt≤n)
    (reg:Virtual.StateOf H V M rows R w K lhs rhs N) (hit:atReg H.env .hit rows)
    (lo:31<base)
    (stamp:Large.receipt sc u x.pre σ dec N (Virtual.vector V lhs rhs) (Virtual.prices M lhs rhs))
    (tr:Debit v D y E g) (track:Tracked u x D) (legal:u.Legal) (tick:g.ticks=1)
    (inv:Invoice F P):
    ∃ s k,Run C (env C u weights) prog ⟨σ,H⟩ (.step s) k ∧
      (∃ G,Scratch.Clean H G ∧ Dispatch sc u x.pre G s dec N rows R w K V M lhs rhs done alt) ∧
      Scratch.Clean H s.file ∧ Virtual.StateOf s.file V M rows R w K lhs rhs N ∧
      atReg s.file.env .hit rows ∧
      ClockHome a C u prog S B base len D₀ (reserve a u (seedHeap x.pre) (n+8)+k) σ s.cpu ∧
      k + owed a u x R w inv + clockBank a u (missFee u R w) y ≤
        clockBank a u (missFee u R w) x + schedule a u x inv R w + inspect a u.n +
          clockPrice a u (missFee u R w)*eventSlots inv+24:=by
  have ready:Ready sc u x.pre:=by
    cases tr.event with
    | edit | join | rise => contradiction
    | pulse c _ _ _ =>exact v.before c
    | release c _ _ _ _ _ _ _ _ =>exact v.before c
  obtain ⟨s,k,p,fee,d,h₁,h₂,h₃,h₄⟩:=h.shared (weights:=weights) loc finish final reg hit lo ready stamp
  refine ⟨s,k,p,d,h₁,h₂,h₃,h₄,?_⟩
  have total:=price tr track legal tick a inv R w
  unfold jobFee at fee
  omega

#print axioms Dock.shared
#print axioms Dock.priced
end Reseat
end Repair
end WordRAM.FieldCPU

