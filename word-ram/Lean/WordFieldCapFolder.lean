import WordClockDock
import WordFieldCapVirtual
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
set_option maxHeartbeats 620000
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

open Arena (Shown)


variable {lo hi:Nat}

def Localized (sc:Scalars P) (u:Input F P) (x:Sheet F P) (dec:Coord→Option Nat)
    (N:Nat) (V:Store) (M:Nat→Int) (name:Nat→Nat) (base len n:Nat)
    (σ:State b f) (tree:Bank x) (lo hi:Nat) : Prop :=
  ∀ {p i j s},AtLeaf tree base p (some ((i,j),s))→
    ∃g:Folder sc u x dec N V M name base len n σ p i j s,
      Cycle.loc g.line g.xs.length≤hi ∧
      (∀k∈g.xs,g.names k+1<hi) ∧
      lo≤index σ (p+len) ∧ (∀k∈g.xs,lo≤index σ (g.names k))

def Between (σ τ:State b f) (lo hi:Nat) :=
  ∀i,lo≤i→i<hi→Small b i→index τ i=index σ i

theorem Between.header (a:Between σ τ lo hi) (v:Header b n (snap F σ) x.line name i j)
    (up:n≤n') (l:lo≤j) (r:j+2<hi) : Header b n' (snap F τ) x.line name i j := by
  refine ⟨v.base,Nat.le_trans v.endAt up,v.cap,?_,?_,?_,Nat.le_trans v.limit up⟩
  · exact (a _ l (by omega) (v.cap.down (by omega))).trans v.block
  · simp only [snap];rw [a _ (by omega) (by omega) (v.cap.down (by omega))];exact v.row
  exact (a _ (by omega) r v.cap).trans v.label

theorem Localized.carry (h:Localized sc u x dec N V M name base len n σ tree lo hi)
    (width:Span b tree base len) (beginAt:lo≤base) (endAt:base+2*len≤hi)
    (a:Between σ τ lo hi) (up:n≤n') :
    Archive sc u x dec N V M name base len n' τ tree := by
  intro p i j s leaf
  obtain ⟨g,bound,range,left,right⟩:=h leaf
  have box:=leaf.bounds
  have size:=width.size
  have same (k:Nat) (l:base≤k) (r:k<base+2*len) :=
    a k (by omega) (by omega) (width.cap.down (by omega))
  have eq (k:Nat) (hk:k∈g.xs):index τ (g.names k)=index σ (g.names k):=by
    have:=g.big k hk
    have:=range k hk
    exact a _ (by omega) (by omega) ((g.active.cap k hk).down (by omega))
  have pe:=same (p+len) (by omega) (by omega)
  refine ⟨⟨g.line,g.slot,g.cut,g.arg,g.xs,g.colorAt,g.J,g.names,g.recv,g.first,g.big,?_,?_,?_,?_,
    (same _ (by omega) (by omega)).trans g.addr,
    (same _ (by omega) (by omega)).trans (g.ready.trans (eq _ g.recv).symm),
    ⟨g.win.big,(same _ (by omega) (by omega)).trans g.win.head,
      (same _ (by omega) (by omega)).trans g.win.mark,
      (same _ (by omega) (by omega)).trans g.win.key,g.win.bound,?_⟩,
    g.cap,g.active,g.suffix,g.jumps,?_⟩⟩
  · rw [pe];exact g.left
  · intro k hk;rw [eq _ hk];exact g.right k hk
  · rw [pe];exact a.header g.leftHead up left (Nat.lt_of_lt_of_le g.left (by omega))
  · intro k hk;rw [eq _ hk]
    exact a.header (g.rightHead k hk) up (right k hk) (Nat.lt_of_lt_of_le (g.right k hk) (by omega))
  · intro z k hz
    have :=(List.getElem?_eq_some_iff.mp hz).choose
    have low:=g.first
    have cap:=g.cap
    simp only [snap]
    unfold Cycle.loc at *
    rw [a _ (by omega) (by omega) (cap.down (by omega)),a _ (by omega) (by omega) (cap.down (by omega)),
      a _ (by omega) (by omega) (cap.down (by omega))]
    exact g.win.cells z k hz
  intro k hk
  have:=g.big k hk
  simp only [snap]
  rw [same _ (by omega) (by omega),a _ (by omega) (range k hk) (g.active.cap k hk)]
  exact g.table k hk

#print axioms Localized.carry
end Reseat
end Repair
end WordRAM.FieldCPU
