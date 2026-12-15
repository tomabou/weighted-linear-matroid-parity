import WordAuditBindLocal
import WordClockResumed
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


local notation "D₂" => directory (RollKernel.Recipe.tab a) (Input.n u)
local notation "N₂" => physical (Input.n u)
local notation "base₂" => startAt D₂ N₂

theorem berth
    (active:Continued sc u x dec m V M name D₂ υ)
    (d:Pane.Directory b n D₂ N₂ X x.line name)
    (ready:ReadyClock sc u x)
    (bound:∀i∈(task x).xs,i<N₂)
    (cuts:x.book.cs.length≤2*grand u)
    (legal:u.Legal)
    (inc:n≤j)
    (model:WordField.Model x.line name top S) (fit:top≤N₂)
    (pcEq:υ.pc.val=pc)
    (size:pc+9+125≤j)
    (room:Small b (reserve a u (seedHeap x) (j+8)))
    (cap:Small b (D₂+53*N₂))
    (high:D₂+103*N₂≤X.ix (header a.tab+1))
    (start:Start prog u (pack B X p) n)
    (buf:Buffer a.tab S N₂ (width u.n) D₂ X)
    (orig:Arena.Shown C B a.tab N₂ D₂ X δ₀ q)
    (low:Arena.Low υ j)
    (prior:Pre (header a.tab) D₂ N₂ α β δ₀ τ)
    (done:Closed τ υ δ₀ α D₂ N₂)
    (on:OnHeader δ₀ X D₂ N₂)
    (shifted:OnHeader α X D₂ N₂)
    (engine:Engine sc u H dec K m R w V M):
    Dock a C u prog S B X sc x dec m R w K V M name top base₂ (spanLen x) D₂ pc (pc+9) j υ H:=by
  have upper:j+8≤reserve a u (seedHeap x) (j+8):=Nat.le_add_right _ _
  have wide:40<header a.tab:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have h:header a.tab≤D₂:=by unfold directory;omega
  have pos:0<N₂:=by
    obtain ⟨g,y⟩:=WordAudit.Clock.Agenda.Shelf.deck legal
    omega
  obtain ⟨s,f⟩:=WordAudit.Clock.Bind.regain prior done wide h high pos orig shifted on (cap.down (by omega)) low
  obtain ⟨shape,c,y,deck⟩:=active.port d f ready
    (fun i z=>Nat.lt_of_lt_of_le (model.lt i z) fit) bound cuts legal inc
    (room.down (by omega)) cap
  have e:rootAt (header a.tab) N₂=D₂+96*N₂:=by unfold rootAt directory physical;omega
  have launch:Start prog u (pack B X pc) j:=
    ⟨⟨by change pc≤j;omega,fun i=>Nat.le_trans (start.moves.2 i) inc⟩,Nat.le_trans start.prog inc,
      Nat.le_trans start.rows inc,Nat.le_trans start.pairs inc,Nat.le_trans start.columns inc⟩
  exact Dock.localized model fit shape c (by omega) h s launch buf active.root size room
    deck (by omega) y ⟨pcEq,active.atKey⟩ engine active.wired

#print axioms berth
end Preorder
end Full
end SeedStage
end Reseat
end Repair
end WordRAM.FieldCPU
