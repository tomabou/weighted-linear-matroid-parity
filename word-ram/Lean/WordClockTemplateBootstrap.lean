import WordClockTemplateTree
import WordClockTemplateCount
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

open Template (firstKey)
open WordAudit.Foreign.Weave (emit)

theorem countPairs (x:Sheet F P):
    (FiveScanFast.starts (task x)).length=2*(task x).xs.length:=by
  rw [shape_eq]
  suffices ∀l:List Nat,(shape x l).length=2*l.length from this _
  intro l;induction l with
  | nil=>rfl
  | cons a l ih=>
    have e:(shape x (a::l)).length=(shape x l).length+2:=rfl
    rw [e,List.length_cons,ih];omega

theorem exactCells (x:Sheet F P):spanLen x=Template.cells (task x).xs.length:=
  size (FiveScanFast.starts (task x)) (FiveScan.levels (task x))

theorem beginKey (x:Sheet F P) (base:Nat):
    firstNode (seedHeap x) base 0=firstKey base (task x).xs.length:=
  entry (FiveScanFast.starts (task x)) (FiveScan.levels (task x)) base 0

def Vacant (σ:State b f) (x:Sheet F P) (name:Nat→Nat) (D N:Nat):Prop:=
    ∀i<N, ¬ Pane.live x.line name i → index σ (Pane.address D N i+2)=N+1

theorem cardTags (g:Grid σ x source D₀ N shift)
    (given:Vacant σ x source D₀ N):
    Template.Census.Tags (index σ) D₀ N ((task x).xs.map source):=by
  intro i h
  by_cases z:i∈(task x).xs.map source
  · obtain ⟨k,mem,rfl⟩:=List.mem_map.mp z
    have e:source k∈(task x).xs.map source:=List.mem_map.mpr ⟨k,mem,rfl⟩
    have value:=(g.card.slot k mem).2.1
    unfold Pane.address at value
    rw [value];exact ⟨fun _=>False.elim (by omega),fun v=>False.elim (v e)⟩
  have gap:¬ Pane.live x.line source i:=fun v=>z (List.mem_map.mpr v)
  have e:=given i h gap
  unfold Pane.address at e;rw [e];exact ⟨fun _=>z,fun _=>Nat.le_refl _⟩

def argCode (T:TensorBlocks.Table):=Template.Census.prepare (header T)
def setup (T:TensorBlocks.Table) (pc:Nat):List Code:=
  WordAudit.Foreign.Weave.emit (argCode T) pc ++ WordAudit.Foreign.Weave.emit Template.blank (pc+WordAudit.Foreign.Weave.width (argCode T))
def entryAt (T:TensorBlocks.Table) (pc:Nat):=
  pc+WordAudit.Foreign.Weave.width (argCode T)+WordAudit.Foreign.Weave.width Template.blank
def opening (N:Nat):=Template.Census.cost N+Template.price N
def stays (j:Nat):Prop:=j<4 ∨ 28≤j ∧ j≠32 ∧ j≠33 ∧ j≠34

structure Begun (σ τ:State b f) (x:Sheet F P) (source:Nat→Nat) (D N shift:Nat):Prop where
  begin:Front τ x source D N shift (startAt D N) (spanLen x) (startAt D N) 0
  head:index τ 34=firstNode (seedHeap x) (startAt D N) 0
  reg:index τ 27=startAt D N
  packet:Template.Block (index τ) (startAt D N+spanLen x) 0 0
    (FiveScan.levels (task x)) (FiveScanFast.starts (task x)).length
  keep:∀i,Small b i → stays i → (i<startAt D N ∨ D+53*N≤i) → index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem wrapped (g:Grid σ x source D₀ N shift)
    (large:34<D₀+11*N) (zero:index σ 2=0)
    (hi:startAt D₀ N+2*spanLen x≤D₀+53*N)
    (install:Template.Assigned (index τ) D₀ N (task x).xs.length)
    (frame:∀i,Small b i → Template.preserved i → (i<startAt D₀ N+spanLen x ∨
       startAt D₀ N+spanLen x+4≤i) → index τ i=index σ i)
    (data:τ.data=σ.data) (out:τ.out=σ.out):Begun σ τ x source D₀ N shift:=by
  obtain ⟨cell,row,latch,stop,head,ptr,two,packet⟩:=install
  rw [←exactCells] at row stop packet
  have cap:=g.room
  have len:5≤spanLen x:=by rw [exactCells];exact minimum _
  unfold startAt at hi
  have q (i:Nat) (sm:Small b i) (v:stays i) (off:i<startAt D₀ N ∨ D₀+53*N≤i):
      index τ i=index σ i:=by
    unfold startAt at off;apply frame _ sm (by unfold stays at v;unfold Template.preserved;omega)
    unfold startAt;omega
  refine ⟨⟨(q _ (cap.down (by omega)) (by unfold stays;decide)
      (by unfold startAt;omega)).trans zero,two,cell,row,stop,ptr,
      g.move ?_⟩,by rw [beginKey];exact head,latch,?_,q,data,out⟩
  · intro i h;unfold boundary at h
    exact q _ (cap.down (by omega)) (by unfold stays;omega) (by unfold startAt;omega)
  rw [countPairs];exact packet

theorem bootstrap (ok:ReadyClock sc u x)
    (g:Grid σ x source D₀ N shift)
    (given:Vacant σ x source D₀ N)
    (large:34<D₀+11*N) (zero:index σ 2=0)
    (hi:startAt D₀ N+2*spanLen x≤D₀+53*N)
    (pos:0<(task x).xs.length)
    (origin:header t≤D₀) (loc:index σ (header t+5)+N=D₀) (count:index σ 1=N)
    (text:At pc (setup t pc) prog) (pcCap:Small b (entryAt t pc)) (here:σ.pc.val=pc)
    (lo:Arena.Low σ n) (lit:Address.static (erase prog)≤n) (room:Small b (n+opening N)):
    ∃τ j, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) j ∧ j≤opening N ∧ τ.pc.val=entryAt t pc ∧
      Begun σ τ x source D₀ N shift:=by
  have low:34<header t:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have top:=g.room
  have size:=g.card.size
  have uniq:(task x).xs.Nodup:=ok.1.state.mounted.st.armed.ready.live.sparse.1
  have uniq':((task x).xs.map source).Nodup:=uniq.map_on g.card.inject
  have fit (i:Nat) (m:i∈(task x).xs.map source):i<N:=by
    obtain ⟨k,h,rfl⟩:=List.mem_map.mp m;exact g.card.bound _ h
  unfold setup at text
  obtain ⟨l,r⟩:=text.split (WordAudit.Foreign.Weave.span _ _)
  unfold entryAt at pcCap
  unfold opening at room
  obtain ⟨v,j,e,y,f,b₁,c₁,d₁,m,dat,out⟩:=Template.Census.run (C:=C) (I:=I) (H:=H)
    (h:=header t) (l.lines (WordAudit.Foreign.Weave.span _ _) (pcCap.down (by omega))) here
    _ uniq' fit (by omega) (cardTags g given) low loc count (capped lo) (room.down (by omega))
    (top.down (by omega))
  rw [List.length_map] at c₁
  have z:index v 2=0:=(m _ (top.down (by omega)) (by unfold Template.Census.free;decide)).trans zero
  have big:Small b (D₀+39*N+Template.cells (task x).xs.length+3):=by
    rw [←exactCells];unfold startAt at hi;apply top.down;omega
  obtain ⟨τ,k,h,fee,w,assigned,kept,data,o⟩:=Template.launch (C:=C) (I:=I) (H:=H)
    (r.lines (WordAudit.Foreign.Weave.span _ _) pcCap) f b₁ c₁ d₁ z pos size large
    (capped (LowNext lit lo e)) (room.down (by omega)) big
  refine ⟨τ,_,e.append h,by unfold opening;omega,w,
    wrapped g large zero hi assigned ?_ (data.trans dat) (o.trans out)⟩
  intro i si q off;unfold startAt at off;rw [exactCells] at off
  exact (kept _ si q off).trans (m _ si (by unfold Template.preserved at q; unfold Template.Census.free;omega))
#print axioms bootstrap
end Preorder
end Full
end SeedStage
end Reseat
end Repair
end WordRAM.FieldCPU
