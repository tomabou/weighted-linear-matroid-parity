import WordClockTemplateEmitter
import WordClockTemplateFrame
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

variable {dst:Nat}
abbrev piece (x:Sheet F P) (d:Nat) (ys:List (Lane x)):Bank x:=
  build (earlier (task x)) (step (task x)) d ys

structure Filled (sc:Scalars P) (u:Input F P) (x:Sheet F P) (dec:Coord→Option Nat)
    (N:Nat) (V:Store) (M:Nat→Int) (source:Nat→Nat) (D₀ shift base len:Nat)
    (σ τ:State b f) (d:Nat) (ys:List (Lane x)) (p parent dst z:Nat):Prop where
  keep:Saved σ τ p len (span d)
  front:Front τ x source D₀ (physical u.n) shift base len (p+span d) (z+ys.length)
  wired:Heap.Seed.Wired sc u x dec N V M (pair sc x) τ (piece x d ys) p parent dst
  receipts:Receipts sc u x dec N V M source D₀ base len τ (piece x d ys) p

theorem LowNext (lit:Address.static (erase prog)≤n) (lo:Arena.Low σ n)
    (e:Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) j):Arena.Low τ (n+j):=
  Arena.bound (s:=⟨σ,H⟩) (t:=⟨τ,H⟩) lo lit e

theorem capped (lo:Arena.Low σ n):Capped (index σ) n:=fun _=>lo _

theorem leaf
    (L:CodeAt b pc stop prog)
    (ok:ReadyClock sc u x)
    (book:Quoted sc u x A H₀ dec m r₀ w₀ K shift (physical u.n) V M L₀ R₀)
    (size:Span b (seedHeap x) base len)
    (low:D₀+39*physical u.n≤base) (front:base+2*len≤D₀+53*physical u.n)
    (hp:base≤p ∧ p+span 0≤base+len)
    (pos:Front σ x A.name D₀ (physical u.n) shift base len p z)
    (packet:Template.Block (index σ) (p+len) parent dst 0 jobs₀.length)
    (shape:Slice x jobs₀ z) (count:jobs₀.length≤2^0)
    (here:σ.pc.val=pc) (bound:Arena.Low σ n) (lit:Address.static (erase prog)≤n)
    (room:Small b (n+bill 20 0)):
    ∃τ j,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) j ∧ j≤bill 20 0 ∧ τ.pc.val=pc ∧
       Filled sc u x dec (rows shift (physical u.n)) (vector V L₀ R₀) (prices M L₀ R₀)
         A.name D₀ shift base len σ τ 0 jobs₀ p parent dst z:=by
  rw [span_zero] at hp
  rw [bill] at room ⊢
  have small:=pos.board.room
  have min:=pos.board.low
  have small33:Small b 33:=small.down (by omega)
  have st:=pos.stage (by omega) (by omega) packet
  obtain ⟨τ,i,e,h,r,pre⟩:=Template.leafReady (C:=C) (I:=I) (H:=H) L.core here st L.leaf
    small33 (capped bound) (room.down (by omega)) (L.endPC.down (by omega))
      (L.endPC.down (by omega)) (L.endPC.down (by omega))
  rw [←pre.keep 25 (small33.down (by decide)) (by unfold shielded;decide)] at r
  have low₁:=LowNext lit bound e
  obtain ⟨υ,j,g,c,atBack,w,t,o⟩:=emitLeaf (C:=C) (I:=I) (H:=H) (dst:=dst)
    L ok book size hp front (prepare pos pre) pre.parentKey shape count r
    (capped low₁) (room.down (by omega))
  obtain ⟨nilTag,ptr,a,b',frame,data,out⟩:=finalLeaf pos (by omega) (by omega) pre w
  have low₂:=LowNext (Nat.le_trans lit (Nat.le_add_right _ i)) low₁ g
  obtain ⟨ω,l,m,g',toPC,ptr',cell,row,keep,data',out'⟩:=Template.sweep (C:=C) (I:=I) (H:=H)
    L.tail atBack count nilTag ptr a b' small33 (capped low₂) (room.down (by omega))
    (L.endPC.down (by omega))
  obtain ⟨saved,moved⟩:=leafClose pos (by omega) (by omega) frame data out cell row ptr'
      keep data' out'
  have big:=size.lo
  have cap:=size.cap
  refine ⟨ω,_,(e.append g).append m,by omega,toPC,⟨saved,moved,?_,?_⟩⟩
  · apply t.keep;rw [Heap.words]
    intro k l r; exact keep _ (cap.down (by omega)) (by unfold Template.safe;omega)
  apply o.move ok cap hp.1 hp.2
  rw [Heap.words]
  intro k sm l; exact keep _ sm (by unfold Template.safe;omega)
#print axioms leaf
end Preorder
end Full
end SeedStage
end Reseat
end Repair
end WordRAM.FieldCPU
