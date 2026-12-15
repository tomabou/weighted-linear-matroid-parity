import WordClockAncestor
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

def snap (F:Type) [Lean.Grind.Field F] (σ:State b f) : Tape F := ⟨index σ,fun _=>0⟩

theorem headerMove {adr:Nat} (h:Header b n X x.line name i adr) (up:n≤n')
    (same:∀j,adr≤j→Small b j→Y.ix j=X.ix j) :
    Header b n' Y x.line name i adr := by
  refine ⟨h.base,Nat.le_trans h.endAt up,h.cap,?_,?_,?_,Nat.le_trans h.limit up⟩
  · exact (same _ (Nat.le_refl _) (h.cap.down (by omega))).trans h.block
  · rw [same _ (by omega) (h.cap.down (by omega))];exact h.row
  exact (same _ (by omega) h.cap).trans h.label

/-- One nonempty leaf of a double-band calendar. Its payload has
the same displacement inside the second band as the leaf in the first.
Rosters follow both bands; shared headers precede both. -/
structure Folder (sc:Scalars P) (u:Input F P) (x:Sheet F P) (dec:Coord→Option Nat)
    (N:Nat) (V:Store) (M:Nat→Int) (name:Nat→Nat) (base len n:Nat)
    (σ:State b f) (p i j:Nat) (r:FiveScanFast.Lane (task x)) where
  line:Nat
  slot:Nat
  cut:Nat
  arg:Nat
  xs:List Nat
  colorAt:Nat→Nat
  J:Nat→Nat
  names:Nat→Nat
  recv:j∈xs
  first:base+2*len≤line
  big:∀i∈xs,base+2*len≤names i
  left:index σ (p+len)+2<base
  right:∀i∈xs,index σ (names i)+2<base
  leftHead:Header b n (snap F σ) x.line name i (index σ (p+len))
  rightHead:∀i∈xs,Header b n (snap F σ) x.line name i (index σ (names i))
  addr:index σ (p+4)=p+len
  ready:index σ (p+len+1)=index σ (names j)
  win:Window (snap F σ) (p+len) line slot cut arg xs colorAt J names
  cap:Small b (Cycle.loc line xs.length)
  active:Access b (p+len) names xs
  suffix:Follows x r i xs colorAt arg cut slot
  jumps:WordClockJump.Good xs colorAt J
  table:Dials sc u x dec N V M (snap F σ) p i names xs

def Archive (sc:Scalars P) (u:Input F P) (x:Sheet F P) (dec:Coord→Option Nat)
    (N:Nat) (V:Store) (M:Nat→Int) (name:Nat→Nat) (base len n:Nat)
    (σ:State b f) (tree:Bank x):Prop :=
  ∀ {p i j s},AtLeaf tree base p (some ((i,j),s))→
    Nonempty (Folder sc u x dec N V M name base len n σ p i j s)

structure Stable (σ τ:State b f) (base len p:Nat):Prop where
  label:index τ (p+1)=index σ (p+1)
  ptr:index τ (p+4)=index σ (p+4)
  left:index τ (p+len)=index σ (p+len)
  bound:index τ (p+len+3)=index σ (p+len+3)
  key:index τ (p+len+4)=index σ (p+len+4)
  high:∀i,base+2*len≤i→Small b i→index τ i=index σ i
  low:∀i,27≤i→i<base→Small b i→index τ i=index σ i

theorem Stable.hdr (a:Stable σ τ base len p) (v:Header b n (snap F σ) x.line name i j)
    (up:n≤n') (hi:j+2<base): Header b n' (snap F τ) x.line name i j := by
  have l:=v.base
  refine ⟨v.base,Nat.le_trans v.endAt up,v.cap,?_,?_,?_,Nat.le_trans v.limit up⟩
  · exact (a.low _ l (by omega) (v.cap.down (by omega))).trans v.block
  · simp only [snap];rw [a.low _ (by omega) (by omega) (v.cap.down (by omega))];exact v.row
  exact (a.low _ (by omega) hi v.cap).trans v.label

theorem Folder.move (h:Folder sc u x dec N V M name base len n σ p i j s₀)
    (a:Stable σ τ base len p) (up:n≤n') (mem:j'∈h.xs)
    (atJ:index τ (p+len+1)=index σ (h.names j'))
    (locAt:index τ (p+len+2)=Cycle.loc h.line slot)
    (next:Follows x s₁ i h.xs h.colorAt h.arg h.cut slot) :
    Nonempty (Folder sc u x dec N V M name base len n' τ p i j' s₁):=by
  have eq (k:Nat) (hk:k∈h.xs):index τ (h.names k)=index σ (h.names k):=
    a.high _ (h.big k hk) ((h.active.cap k hk).down (by omega))
  refine ⟨⟨h.line,slot,h.cut,h.arg,h.xs,h.colorAt,h.J,h.names,mem,h.first,h.big,?_,?_,?_,?_,
    a.ptr.trans h.addr,atJ.trans (eq _ mem).symm,
    ⟨h.win.big,locAt,a.bound.trans h.win.mark,a.key.trans h.win.key,h.win.bound,?_⟩,
    h.cap,h.active,next,h.jumps,?_⟩⟩
  · rw [a.left];exact h.left
  · intro k hk;rw [eq _ hk];exact h.right k hk
  · rw [a.left];exact a.hdr h.leftHead up h.left
  · intro k hk;rw [eq _ hk]
    exact a.hdr (h.rightHead k hk) up (h.right k hk)
  · intro z k hz
    have :=(List.getElem?_eq_some_iff.mp hz).choose
    have low:=h.first
    have cap:=h.cap
    simp only [snap]
    unfold Cycle.loc at *
    rw [a.high _ (by omega) (cap.down (by omega)),a.high _ (by omega) (cap.down (by omega)),
      a.high _ (by omega) (cap.down (by omega))]
    exact h.win.cells z k hz
  intro k hk
  simp only [snap]
  rw [a.label,a.high _ (Nat.le_trans (h.big k hk) (Nat.le_add_right _ _)) (h.active.cap k hk)]
  exact h.table k hk

#print axioms Folder.move
end Reseat
end Repair
end WordRAM.FieldCPU

