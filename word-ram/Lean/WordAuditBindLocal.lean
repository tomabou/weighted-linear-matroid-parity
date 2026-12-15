import WordClockShelf
import WordFieldTrieLayout
import WordAuditBindWired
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


open WordAudit.Clock.Bind (Pre Closed closeBill)
open Native.Low32 (Deck.Given Deck.Result)
variable {α β γ δ₀:State b f}



open WordAudit.Foreign.Weave (OnHeader)
open StencilStartup (directory)
open WordRAM.FieldCPU.Trie (rootAt)

theorem atHeader
    (d:Pane.Directory b n D₀ N X x.line name)
    (after:OnHeader υ X D₀ N)
    (valid:∀i∈(task x).xs,name i<N)
    (bound:∀i∈(task x).xs,i<N)
    (sz:(task x).xs.length≤N)
    (inc:n≤j) (room:Small b j):
    Pane.Directory b j D₀ N (snap F υ) x.line name:=by
  refine ⟨d.lo,Nat.le_trans d.hi inc,room,?_,?_,?_,?_⟩
  · intro i m
    have a:=d.hdr i m
    have l:=valid i m
    refine ⟨a.base,Nat.le_trans a.endAt inc,a.cap,?_,?_,?_,Nat.le_trans a.limit inc⟩
    · exact (after _ (by unfold Pane.address;omega) (by unfold Pane.address;omega)).trans a.block
    · change index υ (Pane.address D₀ N (name i)+1) = 0 ↔ _
      rw [after _ (by unfold Pane.address;omega) (by unfold Pane.address;omega)]
      exact a.row
    exact (after _ (by unfold Pane.address;omega) (by unfold Pane.address;omega)).trans a.label
  · intro i m miss
    exact (after _ (by unfold Pane.address;omega) (by unfold Pane.address;omega)).trans (d.absent i m miss)
  · intro i m
    have:=bound i m
    exact (after _ (by unfold Pane.key;omega) (by unfold Pane.key;omega)).trans (d.ptr _ m)
  intro i k e
  have hi:i<(task x).xs.length:=(List.getElem?_eq_some_iff.mp e).choose
  exact (after _ (by unfold Pane.order;omega) (by unfold Pane.order;omega)).trans (d.list _ _ e)

local notation "D₂" => directory t (Input.n u)
local notation "N₂" => physical (Input.n u)
local notation "base₂" => startAt D₂ N₂

theorem Continued.port
    (a:Continued sc u x dec m V M name D₂ υ)
    (d:Pane.Directory b n D₂ N₂ X x.line name)
    (after:OnHeader υ X D₂ N₂)
    (ready:ReadyClock sc u x)
    (valid:∀i∈(task x).xs,name i<N₂)
    (bound:∀i∈(task x).xs,i<N₂)
    (cuts:x.book.cs.length≤2*grand u)
    (legal:u.Legal)
    (inc:n≤j) (room:Small b j) (fit:Small b (D₂+53*N₂)):
    Span b (seedHeap x) base₂ (spanLen x) ∧ D₂+N₂*9≤base₂ ∧
      base₂+2*spanLen x≤rootAt (header t) N₂ ∧
      Localized sc u x dec m V M name base₂ (spanLen x) j υ (seedHeap x)
        (header t) (rootAt (header t) N₂):=by
  have sz:(task x).xs.length≤N₂:=by
    have z:=RoundState.countAxes ready.1.state.mounted.st ready.1.state.even
    change (task x).xs.length=2*(grand u+x.book.cs.length) at z
    have h:=WordAudit.Clock.Agenda.Shelf.deck legal
    omega
  obtain ⟨sp,vol⟩:=roomAt legal ready.1 cuts fit
  have eq:rootAt (header t) N₂=D₂+96*N₂:=by unfold rootAt directory physical;omega
  rw [eq]
  exact ⟨sp,by unfold startAt;omega,by omega,
    Receipts.localize ready (atHeader d after valid bound sz inc room) valid
      (by unfold directory;omega) a.receipts⟩

#print axioms atHeader
#print axioms Continued.port
end Preorder
end Full
end SeedStage
end Reseat
end Repair
end WordRAM.FieldCPU
