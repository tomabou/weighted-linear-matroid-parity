import WordContactView
import WordClockSourceLane
import WordClockDockImage
import WordFieldBootWinner
import WordClockBirth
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
open WordAudit.Foreign.Weave (OnHeader)
open StencilStartup (directory)
open PortController (span)
open Pane (address)

abbrev baseAt (D N:Nat) := D+48*N
abbrev spanLen (x:Sheet F P):= words (seedHeap x)

structure Headers (b n D₀ N:Nat) (σ:State b f) (x:Sheet F P): Prop where
  small:∀i∈(task x).xs,Pane.address D₀ N i+2<baseAt D₀ N
  hdr:∀i∈(task x).xs,Header b n (snap F σ) x.line id i (Pane.address D₀ N i)

structure Bay (t:TensorBlocks.Table) (u:Input F P) (B:Ctrl F P)
    (b n:Nat) (x:Sheet F P) (X:Tape F) (σ:State b f): Prop where
  fit:PortController.span u≤physical u.n
  span:Span b (seedHeap x) (baseAt (directory t u.n) (physical u.n)) (spanLen x)
  low:directory t u.n+physical u.n*9≤baseAt (directory t u.n) (physical u.n)
  high:baseAt (directory t u.n) (physical u.n)+2*spanLen x≤directory t u.n+53*physical u.n
  front:header t≤directory t u.n
  data:Headers b n (directory t u.n) (physical u.n) σ x

theorem bay (ready:Ready sc u x) (empty:x.book.cs=[]) (legal:u.Legal)
    (old:Gauss.Result t u B b n' x.line X)
    (on:OnHeader σ X (directory t u.n) (physical u.n)) (up:n'≤n)
    (start:Start prog u (pack B X pc) n) (cap:Small b n) : Bay t u B b n x X σ := by
  have sz:=RoundState.countAxes ready.state.mounted.st ready.state.even
  change (task x).xs.length=2*(grand u+x.book.cs.length) at sz
  rw [empty,List.length_nil] at sz
  obtain ⟨pos,Nlo,_⟩:=WordAudit.sizes legal
  have len:spanLen x+4≤36*(task x).xs.length:=(bytes (x:=x) (by omega)).1
  have fit:PortController.span u≤physical u.n:=by
    have:=legal.2.1;unfold PortController.span physical;omega
  have lt (i:Nat) (hi:i∈(task x).xs):i<physical u.n:=
    Nat.lt_of_lt_of_le (old.2.2.2.lt i hi) fit
  have dir:=WordContactView.directory (Y:=snap F σ) old.1 lt lt (by
    change (task x).xs.length≤_; omega) on
  have edge:=old.2.2.1
  have lim:X.ix (header t+1)≤n:=start.moves.2 _
  have lo:=old.1.lo
  refine ⟨fit,⟨?_,rfl,cap.down ?_⟩,?_,?_,?_,⟨?_,?_⟩⟩
  · unfold baseAt;omega
  · unfold baseAt;omega
  · unfold baseAt;omega
  · unfold baseAt;omega
  · have:=old.2.1.ptr;have:=old.2.1.live.rptr;omega
  · intro i hi
    have:=lt i hi;unfold Pane.address baseAt;omega
  · intro i hi
    exact headerMove (x:=x) (dir.hdr i hi) up (fun _ _ _=>rfl)

#print axioms bay
end SeedStage
end Reseat
end Repair
end WordRAM.FieldCPU

