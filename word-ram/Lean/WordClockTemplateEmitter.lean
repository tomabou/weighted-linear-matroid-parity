import WordClockTemplateGrid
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
abbrev value (x:Sheet F P) (jobs:List (Lane x)):=jobs.head?.bind (step (task x))

theorem CodeAt.capAt (L:CodeAt b pc stop prog) (count:Nat):
    Small b (Template.land (pc+268) count):=by
  apply L.endPC.down
  unfold Template.land
  have h:WordAudit.Foreign.Weave.width Template.toggle=6:=by decide
  split <;>omega

theorem CodeAt.mode (L:CodeAt b pc stop prog) (r:Bool):
    Small b (entryPC pc r+67):=by
  apply L.endPC.down
  unfold entryPC
  split<;>omega

theorem tagOK
    (a:AtLeaf (.leaf (step (task x) (sourceLane x i r))) p p'
      (some ((i',j'),s₀))) : p'=p ∧ i'=i ∧
      step (task x) (sourceLane x i r)=some ((i',j'),s₀):=by
  rw [AtLeaf] at a
  have known:=FiveScanFast.cursor (task x) (sourceLane x i r)
  rw [←a.2,FiveScanTree.rest] at known
  unfold sourceLane at known
  rw [FiveScanFast.seed] at known
  have mem:(i',j')∈FiveScan.stream (task x) (i,FiveScan.group (task x) r):=
    known ▸ List.mem_cons_self
  obtain ⟨m,_⟩:=List.mem_filter.mp mem
  obtain ⟨_,_,e⟩:=List.mem_map.mp m
  exact ⟨a.1,(Prod.mk.inj e).1.symm,a.2.symm⟩

theorem emitLeaf
    (L:CodeAt b pc stop prog)
    (ok:ReadyClock sc u x)
    (book:Quoted sc u x A H₀ dec m r₀ w₀ K shift (physical u.n) V M L₀ R₀)
    (size:Span b (seedHeap x) base len) (hp:base≤p ∧ p+5≤base+len)
    (front:base+2*len≤D₀+53*physical u.n)
    (pos:Front σ x A.name D₀ (physical u.n) shift base len p z)
    (back:index σ 12=parent)
    (shape:Slice x jobs₀ z) (count:jobs₀.length≤1)
    (here:σ.pc.val=Template.path (pc+123) (pc+134) (pc+201) jobs₀.length (index σ 25))
    (bound:Capped (index σ) n) (sm:Small b (n+16)):
    ∃τ j,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) j ∧ j≤54 ∧
       τ.pc.val=Template.land (pc+268) jobs₀.length ∧ Shield σ τ p (p+len) ∧
       Heap.Seed.Wired sc u x dec (rows shift (physical u.n)) (vector V L₀ R₀) (prices M L₀ R₀)
          (pair sc x) τ (.leaf (value x jobs₀)) p parent dst ∧
       Receipts sc u x dec (rows shift (physical u.n)) (vector V L₀ R₀) (prices M L₀ R₀)
          A.name D₀ base len τ (.leaf (value x jobs₀)) p:=by
  have low:=size.lo
  cases jobs₀ with
  | nil=>
    obtain ⟨τ,e,d,a,k⟩:=empty (C:=C) (I:=I) (H:=H) (q:=p+len) (x:=x) (u:=u)
      (sc:=sc) (dec:=dec) (N:=rows shift (physical u.n)) (V:=vector V L₀ R₀) (M:=prices M L₀ R₀)
      L.nil (by simpa [Template.path] using here) pos.cell back pos.low (by omega)
      (size.cap.down (by omega)) (L.capAt 0)
    refine ⟨τ,11,e,by decide,d,⟨fun i hi l r y=>a.keep i hi (by omega) r y,a.data,a.out⟩,?_,?_⟩
    · exact k
    intro p i j s h
    rw [AtLeaf] at h
    have:=h.2;contradiction
  | cons s tail=>
    cases tail with
    | cons=>simp at count
    | nil=>
      obtain ⟨i,mi,eq⟩:=shape 0 s rfl
      rw [Nat.add_zero] at mi eq
      subst s
      obtain ⟨line,J,mark,g⟩:=pos.board.active pos.ptr pos.two mi (parity z)
      have p0:σ.pc.val=entryPC pc (parity z):=by
        simpa [Template.path,pos.ptr.even,entryPC,parity] using here
      have c:=L.capAt 1
      obtain ⟨τ,j,e,b,e',r,h,m'⟩:=plant (C:=C) (I:=I) (H:=H) ok mark g book size hp front
        pos.cell pos.row back pos.low (L.active _) (L.mode _) c p0 bound sm
      refine ⟨τ,j,e,b,e',r,h,?_⟩
      intro p' i' j' s' w
      obtain ⟨rfl,rfl,same⟩:=tagOK (i:=i) (r:=parity z) w
      exact ⟨parity z,same,m' (by rw [same];rfl)⟩
#print axioms emitLeaf
end Preorder
end Full
end SeedStage
end Reseat
end Repair
end WordRAM.FieldCPU
