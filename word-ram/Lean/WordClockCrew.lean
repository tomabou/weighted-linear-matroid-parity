import WordClockFile
import WordClockRollOver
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

def remaining (tree:Bank x):Nat :=
  (model (earlier (task x)) (FiveScanFast.series (task x)) tree).length

def reserve (a:Recipe .rect (2*k) (4*k+1)) (u:Input F P) (tree:Bank x) (n:Nat):Nat :=
  n+remaining tree*(StencilRawRead.cost a.tab (width u.n)+24)

theorem reserveNext (a:Recipe .rect (2*k) (4*k+1)) (u:Input F P) (n:Nat)
    (good:Good (earlier (task x)) (FiveScanFast.series (task x)) tree)
    (hit:headKey tree=some g₀) :
    reserve a u (advanceTree tree) (ceiling a u n+24)=reserve a u tree n := by
  have suf:=(FiveScanTree.serving (earlier (task x)) _ _ (FiveScanFast.cursor _) good).2.1
  have front:=(FiveScanTree.front (earlier (task x)) _ good).symm.trans hit
  unfold reserve remaining advanceTree ceiling
  rw [suf]
  cases eq:model (earlier (task x)) (FiveScanFast.series (task x)) tree with
  | nil=>rw [eq] at front;contradiction
  | cons h t =>simp only [List.tail_cons,List.length_cons,Nat.add_mul,Nat.one_mul];omega

def Kept (old σ:State b f) (base len:Nat) :=
  ∀i,27≤i→Small b i→(i<base ∨ base+2*len≤i)→index σ i=index old i

theorem Kept.pin (s:Kept old σ base len) (h:Span b tree base len)
    (pin:Pins σ τ tree base): Kept old τ base len := by
  intro i l cap far
  have:=h.size
  exact (pin _ cap (by omega) (fun e=>by have:=rootBounds e;omega)).trans (s i l cap far)

theorem Kept.move (s:Kept old σ base len) (h:Span b tree base len)
    (leaf:AtLeaf tree base p v₀) (z:Shift σ τ base len p):Kept old τ base len := by
  intro i l cap far
  have:=h.size;have:=leaf.bounds
  exact (z.keep _ l cap (by omega) (by omega) (by omega) (by omega)).trans (s i l cap far)

structure Crew (a:Recipe .rect (2*k) (4*k+1)) (C:Codec F f) (u:Input F P) (prog:List Code)
    (S:FiveStore.Store F) (B:Ctrl F P) (sc:Scalars P) (x:Sheet F P)
    (dec:Coord→Option Nat) (N:Nat) (V:Store) (M:Nat→Int)
    (name:Nat→Nat) (base len D₀ pc fuel:Nat) (old:State b f) (H₀:File b)
    (tree:Bank x) (σ:State b f) (H:File b) (X:Tape F) (n:Nat):Prop where
  span:Span b tree base len
  low:D₀+physical u.n*9≤base
  high:base+2*len≤X.ix (header a.tab+1)
  front:header a.tab≤D₀
  parked:Parked C B X a.tab (physical u.n) D₀ n σ
  start:Start prog u (pack B X pc) n
  buf:Buffer a.tab S (physical u.n) (width u.n) D₀ X
  clean:Scratch.Clean H₀ H
  kept:Kept old σ base len
  latch:index old 27=base
  pos:index σ 15=base
  funds:reserve a u tree n≤fuel
  room:Small b fuel
  stock:Archive sc u x dec N V M name base len n σ tree

theorem Crew.pin (h:Crew a C u prog S B sc x dec N V M name base len D₀ pc fuel old H₀ tree σ H X n)
    (edit:Touched σ τ base (words tree)) (pin:Pins σ τ tree base) (clean:Scratch.Clean H H₁):
    Crew a C u prog S B sc x dec N V M name base len D₀ pc fuel old H₀ tree τ H₁ X n:=by
  have:=h.span.size;have:=h.span.lo;have:=h.high
  exact ⟨h.span,h.low,h.high,h.front,h.parked.touched (h.span.cap.down (by omega))
      edit h.low (by omega) h.buf (h.start.moves.2 _),h.start,h.buf,h.clean.trans clean,
    h.kept.pin h.span pin,h.latch,(edit.keep 15 (h.span.cap.down (by omega)) (by omega)
      (by omega)).trans h.pos,h.funds,h.room,fun {_ _ _ _} l=>Archive.pinned (fun {_ _ _ _} g=>h.stock g) h.span pin l⟩

theorem Crew.roomAfter (h:Crew a C u prog S B sc x dec N V M name base len D₀ pc fuel old H₀ tree σ H X n)
    (good:Good (earlier (task x)) (FiveScanFast.series (task x)) tree)
    (hit:headKey tree=some g₀) : ceiling a u n+24≤fuel := by
  have bound:=h.funds
  rw [←reserveNext _ _ _ good hit] at bound
  exact Nat.le_trans (Nat.le_add_right _ _) bound

theorem Crew.upper (h:Crew a C u prog S B sc x dec N V M name base len D₀ pc fuel old H₀ tree σ H X n)
    (fm:Frame a.tab (physical u.n) D₀ (visible X σ) Y):
    base+2*len≤Y.ix (header a.tab+1):=by
  have e:=fm.base
  have:=StencilQuiet.low a.tab;have:=h.front;have:=h.low
  have:=h.buf.ptr;have:=h.buf.live.rptr
  have f:=(h.parked.fixed (header a.tab+1) (h.span.cap.down (by omega))
    (by omega) (by unfold Arena.pinned;omega))
  rw [viewIx _ _ _ (by omega) (h.span.cap.down (by omega)),f] at e
  exact Nat.le_trans h.high e

#print axioms Crew.pin
#print axioms Crew.upper
end Reseat
end Repair
end WordRAM.FieldCPU

