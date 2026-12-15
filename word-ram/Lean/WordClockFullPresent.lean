import WordClockFullMark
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

theorem Mark.present
    (ok:ReadyClock sc u x) (plus:role x i=.plus)
    (mark:Mark σ x A.name D₀ (physical u.n) shift k i line r)
    (bank:Stock σ x A.name D₀ (physical u.n) i line r J)
    (book:Quoted sc u x A H₀ dec m r₀ w₀ K shift (physical u.n) V M L₀ R₀)
    (size:Span b (seedHeap x) base len) (hp:base≤p ∧ p+5≤base+len)
    (front:base+2*len≤D₀+53*physical u.n)
    (pcell:index σ 20=p) (prow:index σ 21=p+len) (back:index σ 12=parent)
    (same:∀j,Small b j→intact j→index τ j=index σ j)
    (fields:index τ 14=Pane.address D₀ (physical u.n) (A.name i) ∧
      index τ 5=(task x).g.block i ∧ index τ 11=label shift (physical u.n) A.name i r ∧
      index τ 6=Cycle.loc line (cutAt x i r false) ∧ index τ 4=Cycle.loc line (cutAt x i r true)):
    Presented A.name sc u x dec (rows shift (physical u.n)) (vector V L₀ R₀) (prices M L₀ R₀)
      D₀ base len τ p i r line (pointer D₀ (physical u.n) A.name) J parent ∧
      index τ 6=Cycle.loc line (cutAt x i r false):=by
  have a:=mark.card
  have lo:=a.low
  have hi:=a.cap
  have big:26<line:=by have:=bank.first;omega
  have preserve (j:Nat) (sm:Small b j) (gt:26<j):index τ j=index σ j:=
    same j sm (by unfold intact WordAudit.Clock.Agenda.Gap.Pull.keeps WordAudit.Clock.Agenda.Gap.Pull.protects;omega)
  have axes (j:Nat) (h:j∈roster x i r):j∈(task x).xs:=by
    rw [roster,Cuts.bank,Alarm.stableAxis ok,List.mem_mergeSort] at h
    exact (Alarm.laneInfo h).1
  have room (j:Nat) (h:j∈roster x i r):
      D₀+57*physical u.n≤pointer D₀ (physical u.n) A.name j ∧
        pointer D₀ (physical u.n) A.name j+1<D₀+60*physical u.n:=by
    have:=a.bound j (axes j h);unfold pointer;omega
  have keep (j:Nat) (h:j≤26) (v:intact j):index τ j=index σ j:=
    same j (hi.down (by omega)) v
  obtain ⟨left,arg,stored,gap,limit⟩:=fields
  refine ⟨⟨size,hp,Nat.le_trans front bank.first,?_,Nat.le_trans bank.rear (by omega),?_,?_,⟨?_,?_⟩,
    bank.jumps,(bank.keep big preserve).valid,?_,?_,limit,arg,?_,left,?_,?_⟩,gap⟩
  · intro j h;have:=room j h;omega
  · intro j h;have:=room j h;omega
  · intro j h
    have:=room j h
    exact (preserve _ (hi.down (by omega)) (by omega)).trans (a.slot j (axes j h)).2.2.1
  · intro j h;have:=room j h;omega
  · intro j h;exact hi.down (room j h).2.le
  · intro j h
    have jmem:j∈roster x i r:=by rw [roster,Cuts.bank,Alarm.stableAxis ok,List.mem_mergeSort];exact h
    have:=room j jmem
    rw [preserve _ (hi.down (by omega)) (by omega)]
    unfold pointer
    rw [(a.slot j (axes j jmem)).2.2.2.1]
    exact (book.equipped r (!(task x).g.pos i)).stored j h
  · rw [stored]
    exact book.sender i plus r
  · exact (keep 12 (by decide) (by unfold intact WordAudit.Clock.Agenda.Gap.Pull.keeps WordAudit.Clock.Agenda.Gap.Pull.protects;decide)).trans back
  · exact (keep 20 (by decide) (by unfold intact WordAudit.Clock.Agenda.Gap.Pull.keeps WordAudit.Clock.Agenda.Gap.Pull.protects;decide)).trans pcell
  · exact (keep 21 (by decide) (by unfold intact WordAudit.Clock.Agenda.Gap.Pull.keeps WordAudit.Clock.Agenda.Gap.Pull.protects;decide)).trans prow
#print axioms Mark.present
end Full
end SeedStage
end Reseat
end Repair
end WordRAM.FieldCPU
