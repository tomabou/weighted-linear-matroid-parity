import WordClockTemplateBranch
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

variable {dst:Nat} {ω:State b f}

theorem fuse (ok:ReadyClock sc u x) (cap:Small b (base+2*len)) (lo:33<base)
    (hp:base≤p ∧ p+span (d+1)≤base+len)
    (e:Template.Written σ τ p (p+len) parent dst d jobs₀.length)
    (l:Filled sc u x dec N V M source D₀ shift base len τ υ d (jobs₀.take (jobs₀.length/2))
       (p+4) p (first d (p+4+span d) p) z)
    (r:Filled sc u x dec N V M source D₀ shift base len υ ω d (jobs₀.drop (jobs₀.length/2))
       (p+4+span d) p p (z+jobs₀.length/2)):
    Filled sc u x dec N V M source D₀ shift base len σ ω (d+1) jobs₀ p parent dst z:=by
  obtain ⟨fr,a,b'⟩:=closed cap lo hp e l.keep r.keep
  obtain ⟨g,h⟩:=childKeep cap lo hp r.keep
  have j:=r.front
  rw [List.length_drop] at j
  have fit:=hp
  rw [span_add] at fit
  have eq:words (piece x d (jobs₀.take (jobs₀.length/2)))=span d:=size _ _
  have w:=l.wired.keep (by rw [eq];exact g)
  have cert:Receipts sc u x dec N V M source D₀ base len ω
      (piece x d (jobs₀.take (jobs₀.length/2))) (p+4):=Receipts.move ok l.receipts cap (by omega) (by rw [eq];omega) (by rw [eq];exact h)
  refine ⟨fr,?_,?_,?_⟩
  · rw [span_add,show p+(4+span d+span d)=p+4+span d+span d by omega,
      show z+jobs₀.length=z+jobs₀.length/2+(jobs₀.length-jobs₀.length/2) by omega]
    exact j
  · unfold piece;rw [build]
    exact joinAt a (cap.down (by omega)) b' w r.wired
  intro i k y s m
  simp only [piece,build,FiveScanTree.join,AtLeaf,size] at m
  rcases m with q|q
  · exact cert q
  exact r.receipts q

theorem emitTree
    (L:CodeAt b pc stop prog)
    (ok:ReadyClock sc u x)
    (book:Quoted sc u x A H₀ dec m r₀ w₀ K shift (physical u.n) V M L₀ R₀)
    (size:Span b (seedHeap x) base len)
    (low:D₀+39*physical u.n≤base) (front:base+2*len≤D₀+53*physical u.n)
    (hp:base≤p ∧ p+span d≤base+len)
    (pos:Front σ x A.name D₀ (physical u.n) shift base len p z)
    (packet:Template.Block (index σ) (p+len) parent dst d jobs₀.length)
    (shape:Slice x jobs₀ z) (count:jobs₀.length≤2^d)
    (here:σ.pc.val=pc) (bound:Arena.Low σ n) (lit:Address.static (erase prog)≤n)
    (room:Small b (n+bill 20 d)):
    ∃τ j,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) j ∧ j≤bill 20 d ∧ τ.pc.val=pc ∧
       Filled sc u x dec (rows shift (physical u.n)) (vector V L₀ R₀) (prices M L₀ R₀)
         A.name D₀ shift base len σ τ d jobs₀ p parent dst z:=by
  induction d generalizing σ n z p parent dst jobs₀ with
  | zero=>exact leaf L ok book size low front hp pos packet shape count here bound lit room
  | succ d ih=>
    have width:=hp
    rw [span_add] at width
    have cap:=size.cap
    have low₀:=pos.board.low
    have room₀:=room
    rw [bill] at room₀
    obtain ⟨half,other,fee⟩:=middle _ _ count
    have st:=pos.stage (by omega) (by omega) packet
    have w:=minimum d
    obtain ⟨τ,j,g,c,h,e⟩:=Template.send (C:=C) (I:=I) (H:=H) L.core here st
      (cap.down (by rw [rightEq];omega)) (capped bound) (room₀.down (by omega))
    obtain ⟨pre,left⟩:=afterNode pos low front hp e
    have take:(jobs₀.take (jobs₀.length/2)).length=jobs₀.length/2:=by rw [List.length_take];omega
    have takePacket:=left
    rw [←take] at takePacket
    have lit':Address.static (erase prog)≤n+j:=by omega
    obtain ⟨υ,k,a,b',r,v⟩:=ih (p:=p+4) ⟨by omega,by omega⟩ pre takePacket
      (shape.take _) (by rw [take];exact half) h (LowNext lit bound g) lit'
      (room₀.down (by omega))
    have right:=afterLeft cap (by omega) hp e v.keep
    have before:=v.front;rw [take] at before
    have drop:(jobs₀.drop (jobs₀.length/2)).length=jobs₀.length-jobs₀.length/2:=List.length_drop
    rw [←drop] at right
    obtain ⟨ω,t,f,d',stop',v'⟩:=ih (p:=p+4+span d) ⟨by omega,by omega⟩ before right
      (shape.drop _) (by rw [drop];exact other) r (LowNext lit' (LowNext lit bound g) a)
      (by omega) (room₀.down (by omega))
    exact ⟨ω,_,(g.append a).append f,by rw [bill];omega,stop',fuse ok cap (by omega) hp e v v'⟩

#print axioms fuse
#print axioms emitTree
end Preorder
end Full
end SeedStage
end Reseat
end Repair
end WordRAM.FieldCPU
