import WordClockReadout
import WordAliasWrite
namespace WordRAM.Native.Scratch
open Ordinary
variable {b m r w K N : Nat} {H J : File b} {V : Store} {M : Nat → Int}
  {L R : Nat → Nat}

theorem Clean.reg (c:Clean H J) (a:Reg) (i:Int) (h:atReg H.env a i)
    (u:a≠.terms) (v:a≠.blk) (w:a≠.dig) : atReg J.env a i := by
  unfold atReg
  rw [c.env a u v w]
  exact h

theorem Clean.slot (c:Clean H J) (lane:Bool) (a:Bank) (i j k:Nat)
    (e:¬Reserved a (idx b i) (idx b j) (idx b k)) :
    get (J.bank lane) a i j k=get (H.bank lane) a i j k:=by
  unfold get
  rw [c.bank lane _ _ _ _ e]

theorem Clean.registry (c:Clean H J) (lane:Bool)
    (h:Alias.Registry (H.bank lane) L R N m) (small:Small b 8):
    Alias.Registry (J.bank lane) L R N m:=by
  refine ⟨h.slots,?_,?_,?_⟩
  · intro i hi ix
    rw [c.slot]
    · exact h.flags _ hi ix
    intro bad
    have q:=bad.2.2.2
    rw [idx_eq (small.down (by omega))] at q
    omega
  · intro i hi ix
    rw [c.slot]
    · exact h.left _ hi ix
    intro bad
    have q:=bad.2.2.1
    rw [idx_eq (h.slots.down (by omega))] at q
    omega
  intro i hi ix
  rw [c.slot]
  · exact h.right _ hi ix
  intro bad
  have q:=bad.2.2.1
  rw [idx_eq (h.slots.down (by omega))] at q
  omega

theorem Clean.stateOf (c:Clean H J) (h:Virtual.StateOf H V M m r w K L R N) (small:Small b 8):
    Virtual.StateOf J V M m r w K L R N:=by
  refine ⟨⟨c.reg _ _ h.store.br (by decide) (by decide) (by decide),
    c.reg _ _ h.store.bw (by decide) (by decide) (by decide),
    ⟨?_,?_⟩,?_,h.store.norm,h.store.size⟩,
    c.registry false h.tags small,c.registry true h.aux small⟩
  · intro t ht i hi d hd
    exact (c.slot true .digit t i d (fun bad=>by cases bad.1 <;> contradiction)).trans
      (h.store.aux.digits t ht i hi d hd)
  · intro t ht i hi d hd
    exact (c.slot true .gram t i d (fun bad=>by cases bad.1 <;> contradiction)).trans
      (h.store.aux.matrix t ht i hi d hd)
  intro i hi
  exact (c.slot false .digit 0 i 0 (fun bad=>by cases bad.1 <;> contradiction)).trans (h.store.main i hi)

end WordRAM.Native.Scratch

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

variable {rows:Nat} {lhs rhs:Nat→Nat}

theorem Install.readoutStable
    (h:Install a C u prog S B X sc x dec N R w K (Virtual.vector V lhs rhs)
      (Virtual.prices M lhs rhs) name top base len D₀ z n σ H)
    (beginAt:z=pre.length) (code:prog=bundle a pre done tail)
    (small:Small b (returnPc a z+1)) (exit:Small b done)
    (price:Virtual.StateOf H V M rows R w K lhs rhs N)
    (hit:atReg H.env .hit rows):
    ∃ τ j,Run C (env C u weights) prog ⟨σ,H⟩ (.step τ) j ∧
      Received a C u prog S B sc x dec N R w K (Virtual.vector V lhs rhs) (Virtual.prices M lhs rhs)
        base len D₀ (z+109+16) (reserve a u (seedHeap x) n)
        (returnPc a z) done σ H (FiveScan.run (task x)).winner τ ∧
      Scratch.Clean H τ.file ∧ Virtual.StateOf τ.file V M rows R w K lhs rhs N ∧
      atReg τ.file.env .hit rows ∧
      j≤seedCost x R w+effort x R w+FiveScan.reads (task x)*inspect a u.n := by
  obtain ⟨τ,j,run,res,cost⟩:=h.readout (weights:=weights) beginAt code small exit
  obtain ⟨_,_,_,_,_,_,clean,_⟩:=res.1
  have lo:=h.span.lo
  exact ⟨τ,j,run,res,clean,clean.stateOf price (h.span.cap.down (by omega)),
    clean.reg _ _ hit (by decide) (by decide) (by decide),cost⟩

#print axioms Install.readoutStable
end Reseat
end Repair
end WordRAM.FieldCPU

