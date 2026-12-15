
import WordClockLeaf
import WordClockCursor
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

theorem reflex (h:Sound sc u x dec N V M (pair sc x) σ tree base p)
    (hit:(headKey tree).isSome) :
    index σ (owner (pair sc x) tree base)=owner (pair sc x) tree base+1 := by
  induction tree generalizing base p with
  | leaf v=>exact h.2.2 hit
  | node k l r il ir=>
    obtain ⟨_,_,a,c,key,_⟩:=h
    change k.isSome=true at hit
    rw [key,Heap.tie] at hit
    rw [owner]
    split
    next h=>rw [ite_eq_left h] at hit;exact il a hit
    next h=>rw [ite_eq_right h] at hit;exact ir c hit

structure Page (sc:Scalars P) (u:Input F P) (x:Sheet F P)
    (dec:Coord→Option Nat) (N:Nat) (V:Store) (M:Nat→Int)
    (base:Nat) (tree:Bank x) (σ:State b f) (X:Tape F) (t:TensorBlocks.Table)
    (m D₀ n:Nat) where
  q:Nat
  line:Nat
  slot:Nat
  cut:Nat
  arg:Nat
  xs:List Nat
  colorAt:Nat→Nat
  J:Nat→Nat
  names:Nat→Nat
  sender:Nat
  recv:Nat
  z:FiveScanFast.Lane (task x)
  big:27≤base
  latch:X.ix 27=base
  endAt:base+words tree≤q
  pointer:X.ix (owner (pair sc x) tree base+4)=q
  values:Space (b:=b) X t m D₀ (n+24) (owner (pair sc x) tree base) q
  win:Window X q line slot cut arg xs colorAt J names
  cap:Small b (Cycle.loc line xs.length)
  active:Access b q names xs
  selected:item (pair sc x) tree=some ((sender,recv),z)
  suffix:Follows x z sender xs colorAt arg cut slot
  jumps:WordClockJump.Good xs colorAt J
  table:Dials sc u x dec N V M X (owner (pair sc x) tree base) sender names xs
  original:∀i,27≤i→Small b i→X.ix i=index σ i

def Reloads (pk:Page sc u x dec N V M base tree σ X t len D₀ n)
    (C:Codec F f) (B:Ctrl F P) (H:File b) (R w K stop:Nat)
    (inv:Bank x→Machine b f→Prop) :=
  ∀τ:State b f,
    Moved C B X t len D₀ (n+24) base (owner (pair sc x) tree base) pk.q τ→
    Landed X τ (owner (pair sc x) tree base) pk.q pk.line pk.names
      (Cuts.pop pk.xs pk.colorAt pk.J pk.arg pk.cut pk.slot) →
    ∀υ Y,Touched τ υ base (words tree)→υ.pc.val=stop→index υ 8=0→
    Engine sc u Y dec K N R w V M →
    Scratch.Clean H Y → Pins τ υ tree base →
    inv (pop (earlier (task x)) (FiveScanFast.step (task x)) tree).1 ⟨υ,Y⟩

theorem Page.served (pk:Page sc u x dec N V M base tree σ X t len D₀ n)
    (L:CodeAt b miss pc win fail start prog)
    (on:Live sc u x dec N R w K V M base stop inv tree σ H)
    (s:Start prog u (pack B X miss) n) (room:Small b (n+24))
    (resume:Reloads pk C B H R w K stop inv) :
    ∃τ d,Run C (env C u weights) prog (state C H (pack B X miss)) (.step τ) d ∧ d≤42 ∧
      Served sc u x dec N R w K V M base start stop inv tree σ τ := by
  let leaf:=owner (pair sc x) tree base
  have hleaf:=Heap.footprint (pair sc x) tree base
  have big:=pk.big
  have span:=pk.endAt
  have cap:=pk.values.cap
  have hit:(headKey tree).isSome:=by rw [←on.state.invariant.1,pk.selected];rfl
  have link:Linked X base leaf pk.q:=
    ⟨pk.latch,(pk.original _ big (cap.down (by omega))).trans (on.state.invariant.2.2 hit),
      pk.pointer,big,pk.values.low,by omega⟩
  obtain ⟨τ,d,exec,fee,pos,moved,result⟩:=transfer sc C weights H L s room link
    pk.values pk.win pk.cap pk.active
  have stored:X.ix leaf=leaf+1:=
    (pk.original _ pk.values.low (cap.down (by omega))).trans (reflex on.state hit)
  have attr:X.ix (leaf+3)=index σ (leaf+3):=pk.original _ (by unfold leaf;omega)
    (cap.down (by unfold leaf;omega))
  have rolled:=replacedPoint (p:=leaf) rfl pk.selected stored
    (attr.trans on.state.invariant.2.1) pk.values.low (cap.down (by unfold leaf;omega))
    pk.values.apart pk.suffix pk.jumps pk.win.bound pk.table moved result
  exact ⟨_,d,exec,fee,pos,on.engine,moved.isolated big span (cap.down (by omega)) pk.original,
    rolled,moved.up.trans attr,resume _ moved result⟩

#print axioms Page.served
end Reseat
end Repair
end WordRAM.FieldCPU
