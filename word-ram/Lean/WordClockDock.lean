import WordClockStitched
import WordClockPark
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

open Arena (Shown)

structure Dock (a:Recipe .rect (2*k) (4*k+1)) (C:Codec F f) (u:Input F P) (prog:List Code)
    (S:FiveStore.Store F) (B:Ctrl F P) (X:Tape F) (sc:Scalars P) (x:Sheet F P)
    (dec:Coord→Option Nat) (N R w K:Nat) (V:Store) (M:Nat→Int)
    (name:Nat→Nat) (top base len D₀ pc z n:Nat) (σ:State b f) (H:File b):Prop where
  model:WordField.Model x.line name top S
  fit:top≤physical u.n
  span:Span b (seedHeap x) base len
  low:D₀+physical u.n*9≤base
  high:base+2*len≤X.ix (header a.tab+1)
  front:header a.tab≤D₀
  shown:Shown C B a.tab (physical u.n) D₀ X σ n
  start:Start prog u (pack B X pc) n
  buf:Buffer a.tab S (physical u.n) (width u.n) D₀ X
  latch:index σ 27=base
  size:z+125≤n
  room:Small b (reserve a u (seedHeap x) (n+8))
  stock:Archive sc u x dec N V M name base len n σ (seedHeap x)
  regs:σ.pc.val=pc ∧ index σ 8=firstNode (seedHeap x) base 0
  engine:Engine sc u H dec K N R w V M
  wired:Wired sc u x dec N V M (pair sc x) σ (seedHeap x) base 0 0

theorem Dock.install (h:Dock a C u prog S B X sc x dec N R w K V M name top base len D₀ pc z n σ H)
    (site:Site prog shelter pc z) :
    ∃τ j,Run C (env C u weights) prog ⟨σ,H⟩ (.step ⟨τ,H⟩) j ∧ j≤9 ∧
      Install a C u prog S B X sc x dec N R w K V M name top base len D₀ z (n+8) τ H ∧
      (∀i,27≤i→Small b i→index τ i=index σ i):=by
  have small:=h.size
  have lo:=h.span.lo
  have hi:=h.high
  have sz:=h.span.size
  have cap:=h.room.down (show n+8≤reserve a u (seedHeap x) (n+8) from Nat.le_add_right _ _)
  obtain ⟨τ,j,run,cost,pos,valid,root,empty,first,same⟩:=parkedCode C sc weights H site
    h.shown h.regs.1 h.start h.buf cap small (by omega) (by omega) h.latch
  refine ⟨τ,j,run,cost,⟨h.model,h.fit,h.span,h.low,h.high,h.front,valid,?_,h.buf,
    (same _ (by decide) (cap.down (by omega))).trans h.latch,root,h.room,?_,
    ⟨pos,first.trans h.regs.2,empty⟩,h.engine,h.wired.keep ?_⟩,same⟩
  · have init:=increase h.start (Nat.le_add_right n 8)
    exact ⟨⟨show z+109+16≤n+8 by omega,init.moves.2⟩,init.prog,init.rows,init.pairs,init.columns⟩
  · intro p i l s leaf
    obtain ⟨r⟩:=h.stock leaf
    have:=leaf.bounds
    exact r.keep (Stable.whole h.span leaf (fun i dis sm _=>same _ (by omega) sm)) (Nat.le_add_right _ _)
  intro i b e
  exact same _ (by omega) (h.span.cap.down (by omega))

theorem Dock.launch (h:Dock a C u prog S B X sc x dec N R w K V M name top base len D₀ pc z n σ H)
    (site:Site prog shelter pc z) (start:z=pre.length)
    (text:prog=bundle a pre done tail) (small:Small b (returnPc a z+1)) (exit:Small b done):
    ∃σ' τ j,Run C (env C u weights) prog ⟨σ,H⟩ (.step τ) j ∧
      (∀i,27≤i→Small b i→index σ' i=index σ i) ∧
      Ended a C u prog S B x base len D₀ (z+109+16) (reserve a u (seedHeap x) (n+8))
        (returnPc a z) done σ' H (FiveScan.run (task x)).winner τ ∧
      j≤9+seedCost x R w+effort x R w+FiveScan.reads (task x)*inspect a u.n := by
  obtain ⟨σ',p,run,cost,ready,safe⟩:=h.install (weights:=weights) site
  obtain ⟨τ,q,last,ok,fee⟩:=ready.run (weights:=weights) start text small exit
  exact ⟨σ',τ,p+q,run.append last,safe,ok,by omega⟩

#print axioms Dock.launch
end Reseat
end Repair
end WordRAM.FieldCPU

