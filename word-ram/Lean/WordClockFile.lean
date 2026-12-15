import WordClockSpan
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

theorem viewIx (X:Tape F) (σ:State b f) (i:Nat) (h:27≤i) (v:Small b i) :
    (visible X σ).ix i=index σ i:=by simp only [visible];exact ite_eq_left ⟨h,v⟩

theorem Folder.cell (X:Tape F) (a:Span b tree base len)
    (leaf:AtLeaf tree base p v₀) (h:Folder sc u x dec N V M name base len n σ p i j s₀):
    Cell σ n p x.line name i j X:=by
  have:=leaf.bounds;have:=a.lo;have:=a.size
  refine ⟨by omega,a.cap.down (by omega),?_,?_,?_,?_⟩
  · rw [h.addr];omega
  · rw [h.addr];exact a.cap.down (by omega)
  · rw [h.addr]
    have low:=h.leftHead.base
    exact headerMove h.leftHead (Nat.le_refl _) (fun k l=>viewIx _ _ _ (by omega))
  rw [h.addr,h.ready]
  have low:=(h.rightHead j h.recv).base
  exact headerMove (h.rightHead j h.recv) (Nat.le_refl _) (fun k l=>viewIx _ _ _ (by omega))

theorem Folder.window (h:Folder sc u x dec N V M name base len n σ p i j s₀)
    (a:Span b tree base len) (leaf:AtLeaf tree base p v₀)
    (original:∀i,27≤i→Small b i→X.ix i=index σ i):
    Window X (p+len) h.line h.slot h.cut h.arg h.xs h.colorAt h.J h.names:=by
  have:=leaf.bounds;have:=a.lo;have:=a.size
  refine ⟨h.win.big,?_,?_,?_,h.win.bound,?_⟩
  · exact (original _ (by omega) (a.cap.down (by omega))).trans h.win.head
  · exact (original _ (by omega) (a.cap.down (by omega))).trans h.win.mark
  · exact (original _ (by omega) (a.cap.down (by omega))).trans h.win.key
  intro z k eq
  have :=(List.getElem?_eq_some_iff.mp eq).choose
  have low:=h.first
  have cap:=h.cap
  unfold Cycle.loc at *
  rw [original _ (by omega) (cap.down (by omega)),original _ (by omega) (cap.down (by omega)),
    original _ (by omega) (cap.down (by omega))]
  exact h.win.cells z k eq

theorem Folder.dials (h:Folder sc u x dec N V M name base len n σ p i j s₀)
    (a:Span b tree base len) (leaf:AtLeaf tree base p v₀)
    (original:∀i,27≤i→Small b i→X.ix i=index σ i):
    Dials sc u x dec N V M X p i h.names h.xs:=by
  intro k hk
  have:=leaf.bounds;have:=a.lo;have:=a.size;have:=h.big k hk
  rw [original _ (by omega) (a.cap.down (by omega)),original _ (by omega) (h.active.cap k hk)]
  exact h.table _ hk

def Folder.page (h:Folder sc u x dec N V M name base len n σ
        (owner (pair sc x) tree base) i j s₀)
    (a:Span b tree base len)
    (pick:item (pair sc x) tree=some ((i,j),s₀))
    (original:∀i,27≤i→Small b i→X.ix i=index σ i)
    (root:index σ 27=base)
    (low:D₀+d*9≤base)
    (high:base+2*len≤X.ix (StencilPort.header t+1))
    (front:StencilPort.header t≤D₀)
    (values:∀i,X.ix i≤n') :
    Page sc u x dec N V M base tree σ X t d D₀ n' :=
  let leaf:=picked sc tree base
  have bounds:=leaf.bounds
  have lo:=a.lo
  have length:=a.size
  ⟨owner (pair sc x) tree base+len,h.line,h.slot,h.cut,h.arg,h.xs,h.colorAt,h.J,h.names,i,j,s₀,
    by omega,(original _ (by decide) (a.cap.down (by omega))).trans root,by omega,
    (original _ (by omega) (a.cap.down (by omega))).trans h.addr,
    ⟨by omega,by omega,a.cap.down (by omega),by omega,by omega,front,
      fun i=>Nat.le_trans (values i) (Nat.le_add_right _ _)⟩,
    h.window a leaf original,h.cap,h.active,pick,h.suffix,h.jumps,h.dials a leaf original,original⟩

#print axioms Folder.page
end Reseat
end Repair
end WordRAM.FieldCPU

