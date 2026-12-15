import WordClockFolder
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

structure Span (b:Nat) (tree:Bank x) (base len:Nat):Prop where
  lo:28≤base
  size:words tree=len
  cap:Small b (base+2*len)

structure Whole (σ τ:State b f) (base len p:Nat) :Prop extends Stable σ τ base len p where
  recv:index τ (p+len+1)=index σ (p+len+1)
  slot:index τ (p+len+2)=index σ (p+len+2)

theorem Folder.keep (h:Folder sc u x dec N V M name base len n σ p i j s₀)
    (r:Whole σ τ base len p) (up:n≤n') :
    Nonempty (Folder sc u x dec N V M name base len n' τ p i j s₀):=
  h.move r.toStable up h.recv (r.recv.trans h.ready) (r.slot.trans h.win.head) h.suffix

theorem Stable.whole (a:Span b tree base len) (leaf:AtLeaf tree base p v₀)
    (same:∀i,p+1=i ∨ p+4=i ∨ p+len≤i ∨ (27≤i ∧ i<base)→Small b i→¬mutableRoot tree base i→index τ i=index σ i) :
    Whole σ τ base len p := by
  have:=leaf.bounds;have:=a.size
  have m (k:Nat) (lo:p+len≤k) (hi:Small b k) : index τ k=index σ k:=
    same k (by omega) hi (fun e=>by have:=rootBounds e;omega)
  exact ⟨⟨same _ (by omega) (a.cap.down (by omega)) (leaf.fixed (by omega) (by omega)),
    same _ (by omega) (a.cap.down (by omega)) (leaf.fixed (by omega) (by omega)),
    m _ (by omega) (a.cap.down (by omega)),m _ (by omega) (a.cap.down (by omega)),
    m _ (by omega) (a.cap.down (by omega)),fun k l=>m k (by omega),
    fun k l h cap=>same k (by omega) cap (fun e=>by have:=rootBounds e;omega)⟩,
    m _ (by omega) (a.cap.down (by omega)),m _ (by omega) (a.cap.down (by omega))⟩

theorem Archive.pinned (h:Archive sc u x dec N V M name base len n σ tree)
    (a:Span b tree base len) (pin:Pins σ τ tree base) :
    Archive sc u x dec N V M name base len n τ tree := by
  intro p i j s leaf
  obtain ⟨r⟩:=h leaf
  have:=leaf.bounds;have:=a.lo
  exact r.keep (Stable.whole a leaf (fun k v hk=>pin k hk (by omega))) (Nat.le_refl _)

structure Shift (σ τ:State b f) (base len p:Nat):Prop where
  keep:∀i,27≤i→Small b i→i≠p→i≠p+2→i≠p+len+1→i≠p+len+2→index τ i=index σ i

theorem Moved.shift (h:Moved C B X t N D₀ n base p (p+len) τ)
    (orig:∀i,27≤i→Small b i→X.ix i=index σ i) : Shift σ τ base len p :=
  ⟨fun i l r v w u z=>(h.high i l r v w u z).trans (orig i l r)⟩

theorem Shift.rest (h:Shift σ τ base len p) (a:Span b tree base len)
    (l:AtLeaf tree base p v₀) (r:AtLeaf tree base p' v₃) (ne:p'≠p):
    Whole σ τ base len p' := by
  have:=l.bounds;have:=r.bounds;have:=a.size;have:=a.lo
  have far:=(l.disjoint r).resolve_left (by intro e;exact ne e.1.symm)
  have m (k:Nat) (lo:p'+len≤k) (hi:k≤p'+len+4 ∨ base+2*len≤k)
      (cap:Small b k) : index τ k=index σ k:=h.keep _ (by omega) cap (by omega)
        (by omega) (by omega) (by omega)
  refine ⟨⟨?_,?_,m _ (by omega) (by omega) (a.cap.down (by omega)),
    m _ (by omega) (by omega) (a.cap.down (by omega)),
    m _ (by omega) (by omega) (a.cap.down (by omega)),fun k z=>m k (by omega) (Or.inr z),
    fun k lo hi cap=>h.keep k lo cap (by omega) (by omega) (by omega) (by omega)⟩,
    m _ (by omega) (by omega) (a.cap.down (by omega)),
    m _ (by omega) (by omega) (a.cap.down (by omega))⟩
  all_goals apply h.keep <;> first | omega | (apply a.cap.down;omega)

theorem Shift.here (h:Shift σ τ base len p) (a:Span b tree base len)
    (l:AtLeaf tree base p v₀) : Stable σ τ base len p := by
  have:=l.bounds;have:=a.size;have:=a.lo
  refine ⟨?_,?_,?_,?_,?_,fun k z cap=>h.keep k (by omega) cap (by omega) (by omega)
    (by omega) (by omega),fun k lo hi cap=>h.keep k lo cap (by omega) (by omega) (by omega) (by omega)⟩
  all_goals apply h.keep <;> first | omega | (apply a.cap.down;omega)

#print axioms Shift.rest
#print axioms Archive.pinned
end Reseat
end Repair
end WordRAM.FieldCPU

