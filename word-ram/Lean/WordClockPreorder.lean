import WordClockFullLeaf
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

def span (d:Nat):=9*2^d-4
def first : Nat→Nat→Nat→Nat
  | 0,_,fallback=>fallback
  | d+1,p,_=>p+4*d

theorem span_zero: span 0=5:=by decide
theorem span_add (d:Nat):span (d+1)=4+span d+span d:=by
  have:=Nat.two_pow_pos d
  unfold span
  rw [Nat.pow_succ];omega

theorem size (xs:List (Lane x)) (d:Nat):
    words (build (earlier (task x)) (step (task x)) d xs)=span d:=by
  induction d generalizing xs with
  | zero=>rfl
  | succ d ih=>
    rw [build,FiveScanTree.join,words,ih,ih,span_add]

theorem entry (xs:List (Lane x)) (d p parent:Nat):
    firstNode (build (earlier (task x)) (step (task x)) d xs) p parent=first d p parent:=by
  induction d generalizing xs p parent with
  | zero=>rfl
  | succ d ih=>
    rw [build,FiveScanTree.join,firstNode,ih,ih]
    cases d <;>simp [first]
    omega

theorem joinAt {l r:List (Lane x)}
    (head:Heap.Node σ p (p+4) (p+4+span d) parent)
    (cap:Small b (p+span (d+1))) (dst:index σ p=q)
    (lhs:Heap.Seed.Wired sc u x dec N V M (pair sc x) σ
      (build (earlier (task x)) (step (task x)) d l) (p+4) p (first d (p+4+span d) p))
    (rhs:Heap.Seed.Wired sc u x dec N V M (pair sc x) σ
      (build (earlier (task x)) (step (task x)) d r) (p+4+span d) p p):
    Heap.Seed.Wired sc u x dec N V M (pair sc x) σ
      (FiveScanTree.join (earlier (task x))
        (build (earlier (task x)) (step (task x)) d l)
        (build (earlier (task x)) (step (task x)) d r)) p parent q:=by
  apply SeedStage.join _ _ dst
  · rw [entry,size];exact lhs
  · rw [size];exact rhs
  · rw [size];exact head
  rw [size,size]
  rw [span_add] at cap
  simpa [Nat.add_assoc] using cap

/-- Per-node charge c·(span+1) covers unary arithmetic, pushes and both possible leaf tags. -/
def bill (c:Nat):Nat→Nat
  | 0=>6*c
  | d+1=>(span (d+1)+1)*c+2*bill c d
theorem price (c d:Nat):bill c d≤(9*2^d)*(d+1)*c:=by
  induction d with
  | zero=>simp [bill];omega
  | succ d ih=>
    have:=Nat.mul_le_mul_right c (show span (d+1)+1≤9*2^(d+1) by
      have:=Nat.two_pow_pos (d+1);unfold span;omega)
    rw [bill]
    refine Nat.le_trans (Nat.add_le_add this (Nat.mul_le_mul_left 2 ih)) ?_
    rw [Nat.pow_succ]
    exact le_of_eq (by ring)
#print axioms entry
#print axioms joinAt
#print axioms price
end Preorder
end Full
end SeedStage
end Reseat
end Repair
end WordRAM.FieldCPU
