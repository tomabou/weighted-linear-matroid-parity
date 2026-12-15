import WordClockFullPlant
import WordClockGapPrefix
import WordClockGapQuote
import WordClockGapRank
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

theorem high (x:Sheet F P) (i:Nat):2<flag x.line i ↔ role x i=.plus:=by
  unfold flag
  change (_ ↔ x.line.desk.s.g.role i=.plus)
  by_cases h:i∈x.line.desk.shelf.rows <;>cases x.line.desk.s.g.role i <;>simp [h]

theorem inactive (h:¬ role x i=.plus) (r:Bool):step (task x) (sourceLane x i r)=none:=by
  change ¬ (task x).g.role i=.plus at h
  rw [sourceLane,FiveScanFast.start,ite_eq_right h]
  rfl

structure Mark (σ:State b f) (x:Sheet F P) (name:Nat→Nat)
    (D N shift k i line:Nat) (r:Bool):Prop where
  card:Card σ D N shift x name
  atK:(task x).xs[k]?=some i
  pos:index σ 22=D+15*N+k
  rank:index σ 23=D+101*N+k
  two:index σ 24=2
  fetch:index σ (D+101*N+k)=cache D N name i
  full:index σ (cache D N name i)=shift+N+name i
  lower:role x i=.plus→index σ (cache D N name i+offset r false)=Cycle.loc line (cutAt x i r false)
  upper:role x i=.plus→index σ (cache D N name i+offset r true)=Cycle.loc line (cutAt x i r true)

theorem Mark.live (a:Mark σ x name D₀ N shift k i line r):
    ReadyAt (index σ) r (flag x.line i) ((task x).g.block i) (Pane.address D₀ N (name i))
      (label shift N name i r) (Cycle.loc line (cutAt x i r false)) (Cycle.loc line (cutAt x i r true)):=by
  have mem:=List.mem_of_getElem? a.atK
  have b:=a.card.low
  obtain ⟨tag,d,e,k₁,g⟩:=a.card.slot i mem
  refine ⟨by unfold Pane.address;omega,a.two,by rw [a.rank];omega,
    by rw [a.pos,a.card.addr _ _ a.atK],tag,g,?_⟩
  intro hi
  have snd:role x i=.plus:=(high _ _).mp hi
  have ca:=a.fetch
  have top:26<cache D₀ N name i:=by unfold cache;omega
  rw [a.rank,ca,d,k₁,a.full]
  refine ⟨by omega,top,rfl,?_,?_⟩
  · unfold WordAudit.Clock.Agenda.Gap.Pull.dest
    rw [a.rank,ca]
    exact a.lower snd
  unfold WordAudit.Clock.Agenda.Gap.Pull.dest
  rw [a.rank,ca]
  exact a.upper snd

structure Stock (σ:State b f) (x:Sheet F P) (name:Nat→Nat)
    (D N i line:Nat) (r:Bool) (J:Nat→Nat):Prop where
  first:D+53*N≤line
  rear:Cycle.loc line (roster x i r).length≤D+57*N
  valid:Cycle.Array σ line (roster x i r) (task x).g.block J (pointer D N name)
  jumps:WordClockJump.Good (roster x i r) (task x).g.block J

theorem Stock.keep (a:Stock σ x name D₀ N i line r J) (low:26<line)
    (same:∀k,Small b k→26<k→index τ k=index σ k):
    Stock τ x name D₀ N i line r J:=by
  refine ⟨a.first,a.rear,⟨a.valid.lo,a.valid.hi,?_⟩,a.jumps⟩
  intro l j h
  have k:=a.valid.cells l j h
  have len:=(List.getElem?_eq_some_iff.mp h).choose
  have sm:=a.valid.hi
  unfold Cycle.loc at sm
  rw [same _ (sm.down (by unfold Cycle.loc;omega)) (by unfold Cycle.loc;omega),
      same _ (sm.down (by unfold Cycle.loc;omega)) (by unfold Cycle.loc;omega),
      same _ (sm.down (by unfold Cycle.loc;omega)) (by unfold Cycle.loc;omega)]
  exact k

#print axioms Mark.live
end Full
end SeedStage
end Reseat
end Repair
end WordRAM.FieldCPU
