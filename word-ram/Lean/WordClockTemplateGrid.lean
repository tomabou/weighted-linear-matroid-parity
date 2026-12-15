import WordClockTemplatePads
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

structure Grid (σ:State b f) (x:Sheet F P) (source:Nat→Nat) (D N shift:Nat):Prop where
  low:33<D+11*N
  room:Small b (D+102*N)
  card:Card σ D N shift x source
  fetch:∀k i,(task x).xs[k]?=some i → index σ (D+101*N+k)=cache D N source i
  full:∀i∈(task x).xs,index σ (cache D N source i)=shift+N+source i
  stocks:∀i∈(task x).xs,∀r,∃line J,Stock σ x source D N i line r J ∧ (role x i=.plus →
    ∀up,index σ (cache D N source i+offset r up)=Cycle.loc line (cutAt x i r up))

def boundary (D N i:Nat):= D+11*N≤i ∧ i<D+16*N ∨ D+53*N≤i ∧ i<D+102*N

theorem Grid.move (g:Grid σ x source D₀ N shift)
    (same:∀i,boundary D₀ N i → index τ i=index σ i):
    Grid τ x source D₀ N shift:=by
  have size:=g.card.size
  have keep (i:Nat) (m:i∈(task x).xs) (z:Nat) (h:z≤4):
      index τ (cache D₀ N source i+z)=index σ (cache D₀ N source i+z):=by
    have:=g.card.bound _ m
    exact same _ (by unfold boundary cache;omega)
  refine ⟨g.low,g.room,⟨g.card.low,g.card.cap,size,g.card.pos,g.card.bound,g.card.inject,?_,?_⟩,
    ?_,fun i m=>(keep i m 0 (by decide)).trans (g.full _ m),?_⟩
  · intro j i v
    have:=(List.getElem?_eq_some_iff.mp v).choose
    exact (same _ (by unfold boundary;omega)).trans (g.card.addr _ _ v)
  · intro i m
    have:=g.card.bound i m
    rw [same _ (by unfold boundary Pane.address;omega),same _ (by unfold boundary Pane.address;omega),
      same _ (by unfold boundary;omega),same _ (by unfold boundary;omega),
      same _ (by unfold boundary Pane.address;omega)]
    exact g.card.slot _ m
  · intro j i v
    have:=(List.getElem?_eq_some_iff.mp v).choose
    exact (same _ (by unfold boundary;omega)).trans (g.fetch _ _ v)
  intro i m r
  obtain ⟨line,J,a,t⟩:=g.stocks _ m r
  refine ⟨line,J,⟨a.first,a.rear,⟨a.valid.lo,a.valid.hi,?_⟩,a.jumps⟩,?_⟩
  · intro j k h
    have:=(List.getElem?_eq_some_iff.mp h).choose
    have top:=a.first
    have endAt:=a.rear;unfold Cycle.loc at endAt
    rw [same _ (by unfold boundary Cycle.loc;omega),same _ (by unfold boundary Cycle.loc;omega),
      same _ (by unfold boundary Cycle.loc;omega)]
    exact a.valid.cells _ _ h
  intro hi up
  rw [keep i m _ (by cases r<;>cases up<;>decide)]
  exact t hi up

structure Front (σ:State b f) (x:Sheet F P) (source:Nat→Nat)
    (D N shift base len p z:Nat):Prop where
  low:index σ 2=0
  two:index σ 24=2
  cell:index σ 20=p
  row:index σ 21=p+len
  finish:index σ 26=base+len
  ptr:Pointers (index σ) (D+15*N) (D+101*N) z
  board:Grid σ x source D N shift

theorem Grid.active (g:Grid σ x source D₀ N shift)
    (ptr:Pointers (index σ) (D₀+15*N) (D₀+101*N) z)
    (two:index σ 24=2) (mi:(task x).xs[z/2]?=some i) (r:Bool):
    ∃line J,Mark σ x source D₀ N shift (z/2) i line r ∧ Stock σ x source D₀ N i line r J:=by
  have m:=List.mem_of_getElem? mi
  obtain ⟨line,J,h,t⟩:=g.stocks _ m r
  exact ⟨line,J,⟨g.card,mi,ptr.pos,ptr.rank,two,g.fetch _ _ mi,g.full _ m,fun a=>t a false,
    fun a=>t a true⟩,h⟩

def leftOut (j:Nat):Prop:=j<4 ∨ 26≤j ∧ j≠32 ∧ j≠33

structure Saved (σ τ:State b f) (p len c:Nat):Prop where
  keep:∀i,Small b i → leftOut i → (i<p ∨ p+c≤i) → (i<p+len ∨ p+len+c≤i) →
    index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem Grid.reuse (g:Grid σ x source D₀ N shift) (lo:D₀+39*N≤p) (hi:p+len+h≤D₀+53*N)
    (s:Saved σ τ p len h):
    Grid τ x source D₀ N shift:=by
  have:=g.low
  apply g.move
  intro i hi'
  unfold boundary at hi'
  exact s.keep _ (g.room.down (by omega)) (by unfold leftOut;omega) (by omega) (by omega)

theorem Saved.compose (a:Saved σ τ p len j) (b:Saved τ υ (p+j) len k):
    Saved σ υ p len (j+k):=by
  refine ⟨?_,b.data.trans a.data,b.out.trans a.out⟩
  intro i sm l f g
  rw [b.keep _ sm l (by omega) (by omega),a.keep _ sm l (by omega) (by omega)]
#print axioms Grid.move
#print axioms Grid.active
end Preorder
end Full
end SeedStage
end Reseat
end Repair
end WordRAM.FieldCPU
