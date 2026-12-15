import WordClockTemplateBootstrap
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

def preserveAt (D N i:Nat):=stays i ∧ (i<startAt D N ∨ D+53*N≤i)
structure BuiltAt (sc:Scalars P) (u:Input F P) (x:Sheet F P) (dec:Coord→Option Nat)
    (N:Nat) (V:Store) (M:Nat→Int) (source:Nat→Nat) (D₀:Nat)
    (σ τ:State b f):Prop where
  root:index τ 27=startAt D₀ (physical u.n)
  atKey:index τ 8=firstNode (seedHeap x) (startAt D₀ (physical u.n)) 0
  wired:Heap.Seed.Wired sc u x dec N V M (pair sc x) τ (seedHeap x) (startAt D₀ (physical u.n)) 0 0
  receipts:Receipts sc u x dec N V M source D₀ (startAt D₀ (physical u.n)) (spanLen x)
      τ (seedHeap x) (startAt D₀ (physical u.n))
  keep:∀i,Small b i → preserveAt D₀ (physical u.n) i → index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem finish {ω:State b f}
    (ok:ReadyClock sc u x)
    (pre:Begun σ τ x source D₀ (physical u.n) shift)
    (large:34<D₀+11*physical u.n)
    (cap:Small b (startAt D₀ (physical u.n)+2*spanLen x))
    (hi:startAt D₀ (physical u.n)+2*spanLen x≤D₀+53*physical u.n)
    (leaf:Filled sc u x dec N V M source D₀ shift (startAt D₀ (physical u.n)) (spanLen x)
      τ υ (FiveScan.levels (task x)) (FiveScanFast.starts (task x)) (startAt D₀ (physical u.n)) 0 0 0)
    (same:∀i,Small b i → i≠8 → index ω i=index υ i)
    (key:index ω 8=index υ 34) (dat:ω.data=υ.data) (out:ω.out=υ.out):
    BuiltAt sc u x dec N V M source D₀ σ ω:=by
  have lenEq:span (FiveScan.levels (task x))=spanLen x:=(size _ _).symm
  have lo:34<startAt D₀ (physical u.n):=by unfold startAt;omega
  have hold (i:Nat) (c:Small b i) (v:leftOut i)
      (h:i<startAt D₀ (physical u.n) ∨ D₀+53*physical u.n≤i):index υ i=index τ i:=
    leaf.keep.keep _ c v (by omega) (by omega)
  have k (i:Nat) (c:Small b i) (v:i=27 ∨ i=34):index υ i=index τ i:=
    hold i c (by unfold leftOut;omega) (by omega)
  refine ⟨(same _ (cap.down (by omega)) (by decide)).trans
     ((k _ (cap.down (by omega)) (by decide)).trans pre.reg),
    key.trans ((k _ (cap.down (by omega)) (by decide)).trans pre.head),?_,?_,?_,
    dat.trans (leaf.keep.data.trans pre.data),out.trans (leaf.keep.out.trans pre.out)⟩
  · apply leaf.wired.keep
    change Heap.Agrees υ ω _ (spanLen x)
    intro i l r
    exact same _ (cap.down (by omega)) (by omega)
  · apply Receipts.move ok leaf.receipts cap (by omega) (by exact Nat.le_refl _)
    exact fun _ c g=>same _ c (by omega)
  intro i sm v
  obtain ⟨v,h⟩:=v
  rw [same i sm (by unfold stays at v;omega),hold i sm (by unfold leftOut; unfold stays at v;omega) h]
  exact pre.keep _ sm v h

def footer (pc:Nat):=WordAudit.Foreign.Weave.emit (WordAudit.Foreign.Weave.copy 8 34) pc
def closeBill (x:Sheet F P):=bill 20 (FiveScan.levels (task x))+2

theorem popAll
    (L:CodeAt b pc stop prog) (foot:Lines b stop (footer stop) prog)
    (ok:ReadyClock sc u x)
    (book:Quoted sc u x A H₀ dec m r₀ w₀ K shift (physical u.n) V M L₀ R₀)
    (size:Span b (seedHeap x) (startAt D₀ (physical u.n)) (spanLen x))
    (large:34<D₀+11*physical u.n)
    (hi:startAt D₀ (physical u.n)+2*spanLen x≤D₀+53*physical u.n)
    (pre:Begun σ τ x A.name D₀ (physical u.n) shift)
    (here:τ.pc.val=pc) (bound:Arena.Low τ n) (lit:Address.static (erase prog)≤n)
    (room:Small b (n+closeBill x)):
    ∃ω j,Run C I prog ⟨τ,H⟩ (.step ⟨ω,H⟩) j ∧ j≤closeBill x ∧ ω.pc.val=stop+1 ∧
       BuiltAt sc u x dec (rows shift (physical u.n)) (vector V L₀ R₀) (prices M L₀ R₀)
         A.name D₀ σ ω:=by
  have lenEq:span (FiveScan.levels (task x))=spanLen x:=(Preorder.size _ _).symm
  have count:(FiveScanFast.starts (task x)).length≤2^(FiveScan.levels (task x)):=by
    rw [countPairs]
    exact Nat.le_of_lt Nat.lt_log2_self
  have cap:=size.cap
  have min:34<startAt D₀ (physical u.n):=by unfold startAt;omega
  have sm:Small b 34:=cap.down (by omega)
  unfold closeBill at room ⊢
  obtain ⟨υ,j,r,e,h,w⟩:=emitTree (C:=C) (I:=I) (H:=H) L ok book size (Nat.le_refl _) hi
    ⟨Nat.le_refl _,by omega⟩ pre.begin pre.packet (origin x) count here bound lit (room.down (by omega))
  have done:index υ 26≤index υ 20:=by rw [w.front.finish,w.front.cell,lenEq]
  obtain ⟨v,f,c,q,t,g⟩:=Template.leave (C:=C) (I:=I) (H:=H) L.core h done (sm.down (by omega))
    (capped (LowNext lit bound r)) (room.down (by omega)) L.exit
  obtain ⟨ω,u,l,o,y,a,m⟩:=Template.landAt (C:=C) (I:=I) (H:=H) foot c sm
    (capped (LowNext (Nat.le_trans lit (Nat.le_add_right _ _)) (LowNext lit bound r) f))
    (room.down (by omega))
  exact ⟨ω,_,(r.append f).append u,by omega,l,
      finish ok pre large cap hi w (fun i si e=>(y _ si e).trans (q _ si))
        (o.trans (q 34 sm)) (a.trans t) (m.trans g)⟩

#print axioms finish
#print axioms popAll
end Preorder
end Full
end SeedStage
end Reseat
end Repair
end WordRAM.FieldCPU
