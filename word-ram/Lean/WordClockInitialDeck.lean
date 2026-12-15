import WordClockSourceLane
import WordClockBay
import WordFieldBootWinner
import WordClockBirth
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
open WordAudit.Foreign.Weave (OnHeader)
open StencilStartup (directory)
open PortController (span)
open Pane (address)

open FiveScanFast (step starts)
open FiveScan (levels)
variable {r:Bool} {ls₀:List (Lane x)}

def location (x:Sheet F P) : Nat→List (Lane x)→Nat→Nat→Lane x→Prop
 | 0,ls,b,p,s=> b=p ∧ ls.head?=some s
 | l+1,ls,b,p,s=>
   let left:=ls.take (ls.length/2)
   let right:=ls.drop (ls.length/2)
   location x l left (b+4) p s ∨ location x l right
     (b+4+words (FiveScanTree.build (earlier (task x)) (step (task x)) l left)) p s

def seat (x:Sheet F P) (base p i:Nat) (r:Bool):=
  location x (levels (task x)) (starts (task x)) base p (sourceLane x i r)

theorem found (e:AtLeaf (FiveScanTree.build (earlier (task x)) (step (task x)) n ls₀) base p
      (some ((i,j),s₀))) : ∃k∈ls₀, location x n ls₀ base p k ∧ step (task x) k=some ((i,j),s₀):=by
  induction n generalizing ls₀ base with
  | zero=>
    cases ls₀ with
    | nil =>
      rw [FiveScanTree.build,AtLeaf] at e;have:=e.2;contradiction
    | cons z t=>
      rw [FiveScanTree.build,AtLeaf] at e
      exact ⟨z,List.mem_cons_self,⟨e.1.symm,rfl⟩,e.2.symm⟩
  | succ n ih=>
    simp only [FiveScanTree.build,FiveScanTree.join,AtLeaf] at e
    rcases e with f|f
    · obtain ⟨z,k,l,q⟩:=ih f;exact ⟨z,List.mem_of_mem_take k,Or.inl l,q⟩
    · obtain ⟨z,k,l,q⟩:=ih f;exact ⟨z,List.mem_of_mem_drop k,Or.inr l,q⟩

theorem occupant (h:AtLeaf (seedHeap x) base p (some ((i,j),s₀))) :
    i∈(task x).xs ∧ role x i=.plus ∧ ∃r,seat x base p i r ∧ step (task x) (sourceLane x i r)=some ((i,j),s₀):=by
  obtain ⟨s,m,loc,eq⟩:=found h
  obtain ⟨k,ma,r,rfl⟩:=sourceLanes m
  have known:=FiveScanFast.cursor (task x) (sourceLane x k r)
  rw [eq,FiveScanTree.rest] at known
  unfold sourceLane at known
  rw [FiveScanFast.seed] at known
  have mem:(i,j)∈FiveScan.stream (task x) (k,FiveScan.group (task x) r):=
    known ▸ List.mem_cons_self
  obtain ⟨m,h⟩:=List.mem_filter.mp mem
  obtain ⟨_,_,e⟩:=List.mem_map.mp m
  have eq':k=i:=(Prod.mk.inj e).1
  subst k
  simp only [FiveScan.eligible,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨ma,h.1.1,r,loc,eq⟩

structure Pad (sc:Scalars P) (u:Input F P) (x:Sheet F P) (dec:Coord→Option Nat)
    (N:Nat) (V:Store) (M:Nat→Int) (D₀ base len:Nat) (σ:State b f) (p i:Nat) (r:Bool) where
  line:Nat
  names:Nat→Nat
  J:Nat→Nat
  first:base+2*len≤line
  big:∀k∈roster x i r,base+2*len≤names k
  left:index σ (p+len)=Pane.address D₀ (physical u.n) i
  right:∀k∈roster x i r,index σ (names k)=Pane.address D₀ (physical u.n) k
  addr:index σ (p+4)=p+len
  land:∀j slot,Cuts.pop (roster x i r) (task x).g.block J ((task x).g.block i)
      (cutAt x i r true) (cutAt x i r false)=some (j,slot) →
    index σ (p+len+1)=index σ (names j) ∧
    Window (snap F σ) (p+len) line slot (cutAt x i r true) ((task x).g.block i)
      (roster x i r) (task x).g.block J names
  cap:Small b (Cycle.loc line (roster x i r).length)
  active:Access b (p+len) names (roster x i r)
  jumps:WordClockJump.Good (roster x i r) (task x).g.block J
  ltag:Label sc (Ground u) V M dec N (index σ (p+1)) (firstLeg sc x r i)
  rtag:∀k∈Alarm.raw x r (!(task x).g.pos i),
      Label sc (Ground u) V M dec N (index σ (names k+1)) (quoteKey sc x r k)

def Deck (sc:Scalars P) (u:Input F P) (x:Sheet F P) (dec:Coord→Option Nat)
    (N:Nat) (V:Store) (M:Nat→Int) (D₀ base len:Nat) (σ:State b f):Prop :=
  ∀p i r,i∈(task x).xs → role x i=.plus→seat x base p i r→
    (step (task x) (sourceLane x i r)).isSome→Nonempty (Pad sc u x dec N V M D₀ base len σ p i r)

theorem Deck.archive (ready:ReadyClock sc u x) (heads:Headers b n D₀ (physical u.n) σ x)
    (d:Deck sc u x dec N V M D₀ (baseAt D₀ (physical u.n)) len σ):
    Archive sc u x dec N V M id (baseAt D₀ (physical u.n)) len n σ (seedHeap x):=by
  intro p i j s e
  obtain ⟨ma,snd,r,pos,st⟩:=occupant e
  obtain ⟨a⟩:=d p i r ma snd pos (by rw [st];rfl)
  obtain ⟨slot,pop,mem,next⟩:=loaded snd st a.jumps
  obtain ⟨recv,win⟩:=a.land j slot pop
  have m (k:Nat) (h:k∈roster x i r):k∈(task x).xs:=by
    rw [roster,Cuts.bank,Alarm.stableAxis ready,List.mem_mergeSort] at h
    exact (Alarm.laneInfo h).1
  refine ⟨⟨a.line,slot,_,_,_,_,a.J,a.names,mem,a.first,a.big,?_,?_,?_,?_,a.addr,recv,
    win,a.cap,a.active,next,a.jumps,dials (X:=snap F σ) ready snd a.ltag a.rtag⟩⟩
  · rw [a.left];exact heads.small _ ma
  · intro k hk;rw [a.right _ hk];exact heads.small _ (m _ hk)
  · rw [a.left];exact heads.hdr _ ma
  · intro k hk;rw [a.right _ hk];exact heads.hdr _ (m _ hk)

#print axioms Deck.archive
end SeedStage
end Reseat
end Repair
end WordRAM.FieldCPU


