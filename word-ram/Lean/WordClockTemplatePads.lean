import WordClockTemplateImage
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

abbrev Receipts (sc:Scalars P) (u:Input F P) (x:Sheet F P) (dec:Coord→Option Nat)
    (N:Nat) (V:Store) (M:Nat→Int) (source:Nat→Nat) (D₀ base len:Nat)
    (σ:State b f) (tree:Bank x) (z:Nat):Prop :=
  ∀{p i j s}, AtLeaf tree z p (some ((i,j),s)) → ∃ r,
    step (task x) (sourceLane x i r)=some ((i,j),s) ∧
    Nonempty (Pad source sc u x dec N V M D₀ base len σ p i r)

theorem receiver (ok:ReadyClock sc u x) (i:Nat) (r:Bool)
    (k:Nat) (m:k∈Alarm.raw x r (!(task x).g.pos i)):k∈roster x i r:=by
  rw [roster,Cuts.bank,Alarm.stableAxis ok,List.mem_mergeSort]
  exact m

structure Anchored (σ τ:State b f) (base len p:Nat):Prop where
  label:index τ (p+1)=index σ (p+1)
  ptr:index τ (p+4)=index σ (p+4)
  left:index τ (p+len)=index σ (p+len)
  bound:index τ (p+len+3)=index σ (p+len+3)
  key:index τ (p+len+4)=index σ (p+len+4)
  high:∀i,base+2*len≤i→Small b i→index τ i=index σ i
  recv:index τ (p+len+1)=index σ (p+len+1)
  slot:index τ (p+len+2)=index σ (p+len+2)

theorem preserve (ok:ReadyClock sc u x) (h:Pad source sc u x dec N V M D₀ base len σ p i r)
    (a:Anchored σ τ base len p):
    Nonempty (Pad source sc u x dec N V M D₀ base len τ p i r):=by
  have eq (k:Nat) (hk:k∈roster x i r):index τ (h.names k)=index σ (h.names k):=
    a.high _ (h.big k hk) ((h.active.cap k hk).down (by omega))
  refine ⟨⟨h.line,h.names,h.J,h.first,h.big,h.rear,h.descs,a.left.trans h.left,
    fun k hk=>(eq k hk).trans (h.right _ hk),a.ptr.trans h.addr,?_,h.cap,h.active,h.jumps,
    by rw [a.label];exact h.ltag,?_⟩⟩
  · intro j sl pop
    obtain ⟨e,w⟩:=h.land j sl pop
    have mem:=((boundPop pop).resolve_right (Nat.not_lt_of_ge w.bound)).2
    refine ⟨a.recv.trans (e.trans (eq _ mem).symm),w.big,a.slot.trans w.head,a.bound.trans w.mark,
      a.key.trans w.key,w.bound,?_⟩
    intro z y hy
    have l:=(List.getElem?_eq_some_iff.mp hy).choose
    have lo:=h.first
    have sm:=h.cap;unfold Cycle.loc at sm
    simp only [snap]
    rw [a.high _ (by unfold Cycle.loc;omega) (sm.down (by unfold Cycle.loc;omega)),
      a.high _ (by unfold Cycle.loc;omega) (sm.down (by unfold Cycle.loc;omega)),
      a.high _ (by unfold Cycle.loc;omega) (sm.down (by unfold Cycle.loc;omega))]
    exact w.cells _ _ hy
  intro k hk
  have l:=receiver ok i r _ hk;have high:=h.big _ l
  rw [a.high _ (by omega) (h.active.cap _ l)]
  exact h.rtag _ hk

theorem Receipts.move (ok:ReadyClock sc u x) (h:Receipts sc u x dec N V M source D₀ base len σ tree z)
    (size:Small b (base+2*len)) (_lo:base≤z) (hi:z+words tree≤base+len)
    (eq:∀i, Small b i → (z≤i ∧ i<z+words tree ∨ z+len≤i ∧ i<z+len+words tree ∨
      base+2*len≤i) → index τ i=index σ i):
    Receipts sc u x dec N V M source D₀ base len τ tree z:=by
  intro p i j s e
  obtain ⟨r,k,⟨a⟩⟩:=h e
  have:=e.bounds
  refine ⟨r,k,preserve ok a ?_⟩
  refine ⟨?_,?_,?_,?_,?_,fun i l m=>eq _ m (by omega),?_,?_⟩ <;>
    exact eq _ (size.down (by omega)) (by omega)

theorem Receipts.localize (ready:ReadyClock sc u x)
    (head:Pane.Directory b n D₀ (physical u.n) (snap F σ) x.line source)
    (valid:∀i∈(task x).xs,source i<physical u.n) (lo:header t≤D₀)
    (d:Receipts sc u x dec N V M source D₀ (startAt D₀ (physical u.n)) len σ (seedHeap x)
      (startAt D₀ (physical u.n))):
    Localized sc u x dec N V M source (startAt D₀ (physical u.n)) len n σ (seedHeap x)
      (header t) (D₀+96*physical u.n):=by
  intro p i j s e
  obtain ⟨ma,snd,_⟩:=occupant e
  obtain ⟨r,st,⟨a⟩⟩:=d e
  obtain ⟨slot,pop,mem,next⟩:=loaded snd st a.jumps
  obtain ⟨recv,win⟩:=a.land j slot pop
  have m (k:Nat) (h:k∈roster x i r):k∈(task x).xs:=by
    rw [roster,Cuts.bank,Alarm.stableAxis ready,List.mem_mergeSort] at h
    exact (Alarm.laneInfo h).1

  have first (k:Nat) (mk:k∈(task x).xs):Pane.address D₀ (physical u.n) (source k)+2<
      startAt D₀ (physical u.n):=by
    have:=valid k mk;unfold Pane.address startAt;omega
  have left:=a.left
  have right:=a.right
  refine ⟨⟨a.line,slot,_,_,_,_,a.J,a.names,mem,a.first,a.big,?_,?_,?_,?_,a.addr,recv,
    win,a.cap,a.active,next,a.jumps,dials (X:=snap F σ) ready snd a.ltag a.rtag⟩,
    a.rear,a.descs,?_,?_⟩
  · rw [a.left];exact first _ ma
  · intro k hk;rw [a.right _ hk];exact first _ (m _ hk)
  · rw [a.left];exact head.hdr _ ma
  · intro k hk;rw [a.right _ hk];exact head.hdr _ (m _ hk)
  · rw [left];unfold Pane.address;omega
  intro k hk
  change header t≤index σ (a.names k)
  rw [right k hk];unfold Pane.address;omega


#print axioms Receipts.localize
#print axioms preserve
end Preorder
end Full
end SeedStage
end Reseat
end Repair
end WordRAM.FieldCPU
