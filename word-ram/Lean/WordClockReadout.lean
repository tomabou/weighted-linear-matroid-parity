import WordClockDock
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

def Received (a:Recipe .rect (2*k) (4*k+1)) (C:Codec F f) (u:Input F P) (prog:List Code)
    (S:FiveStore.Store F) (B:Ctrl F P) (sc:Scalars P) (x:Sheet F P)
    (dec:Coord→Option Nat) (N R w K:Nat) (V:Store) (M:Nat→Int)
    (base len D₀ pc fuel retPc done:Nat) (old:State b f) (H₀:File b)
    (result:Option Key) (s:Machine b f) :=
  Ended a C u prog S B x base len D₀ pc fuel retPc done old H₀ result s ∧
  Engine sc u s.file dec K N R w V M ∧ index s.cpu 27=base ∧
  ∀g,result=some g→
    let ptr:=index s.cpu base
    base<ptr ∧ ptr+1<base+len ∧
      Cap.Offer sc u x s.cpu dec N V M ptr (ptr+1) (pair sc x g)

theorem Crew.received
    (r:Crew a C u prog S B sc x dec N V M name base len D₀ pc fuel old H₀ tree σ H X n)
    (good:Good (earlier (task x)) (FiveScanFast.series (task x)) tree)
    (hit:headKey tree=some g₀)
    (ok:Heap.Sound sc u x dec N V M (pair sc x) σ tree base 0)
    (eng:Engine sc u H dec K N R w V M)
    (v:Answer C a u S B (visible X σ) x g₀ H D₀ retPc miss prog pc n s)
    (nz:FiveScan.lookup (task x) g₀≠0):
    Received a C u prog S B sc x dec N R w K V M base len D₀ pc fuel retPc done old H₀ (some g₀) s := by
  refine ⟨r.found good hit v nz,?_⟩
  obtain ⟨Y,_,_,_,fixed,pre,rfl⟩:=v
  have small:Small b (ceiling a u n):=r.room.down (Nat.le_trans (Nat.le_add_right _ _) (r.roomAfter good hit))
  let τ:=slice B C b Y (if FiveScan.lookup (task x) g₀=0 then miss else retPc+1)
  have eq (i:Nat) (lo:27≤i) (sm:Small b i):index τ i=index σ i:=
    (keyAt B C Y _ small pre.moves.2 i sm).trans ((fixed i lo).trans (viewIx _ _ _ lo sm))
  have l:=r.span.lo;have sz:=r.span.size
  have sm:=r.span.cap
  have here:index τ 27=base:=(eq _ (by decide) (sm.down (by omega))).trans
    ((r.kept _ (by decide) (sm.down (by omega)) (.inl (by omega))).trans r.latch)
  refine ⟨eng,here,?_⟩
  intro g e
  obtain rfl:=Option.some.inj e
  change base<index τ base ∧ index τ base+1<base+len ∧
    Cap.Offer sc u x τ dec N V M (index τ base) (index τ base+1) (pair sc x g₀)
  rw [eq _ (by omega) (sm.down (by omega))]
  have pack:=ok.packed
  have tv:=pack.typed
  rw [hit,Heap.tag] at tv
  obtain ⟨_,ad⟩:=tv
  have range:=pack.localRow (by rw [hit];rfl)
  obtain ⟨A,B',ok',a',b'⟩:=ad.content
  exact ⟨range.1,by omega,ad.leg₁,ad.leg₂,ad.fit₁,ad.fit₂,A,B',ok',
    by rw [eq _ (by omega) ad.fit₁];exact a',by rw [eq _ (by omega) ad.fit₂];exact b'⟩

theorem paidInventory (data:WordField.Model x.line name top S) (fit:top≤physical u.n) :
    Inventory a C u prog S sc x dec N R w K V M base z done
      (patrol a C u prog S B sc x dec N V M name base len D₀ (z+109+16) fuel old H₀)
      (Received a C u prog S B sc x dec N R w K V M base len D₀ (z+109+16) fuel (returnPc a z) done old H₀):=by
  constructor
  · intro tree σ H on; obtain ⟨_,_,r⟩:=on.control;exact r.pos
  · intro tree σ τ H on _ change pos no;obtain ⟨_,_,r⟩:=on.control
    have l:=r.span.lo
    have sm:=r.span.cap
    have same:index τ 27=base:=(change.keep _ (sm.down (by omega)) (by decide) (by decide)).trans
      ((r.kept _ (by decide) (sm.down (by omega)) (.inl (by omega))).trans r.latch)
    exact ⟨r.empty change pos no,on.engine,same,fun _ y=>nomatch y⟩
  intro tree σ H g live hit _
  obtain ⟨i,j⟩:=g
  obtain ⟨X,n,r⟩:=live.control
  have eq:=live.state.invariant.1.trans hit
  have pick:∃s₀,item (pair sc x) tree=some ((i,j),s₀):=by
    cases h:item (pair sc x) tree with
    | none=>rw [h] at eq;contradiction
    | some w=>
      obtain ⟨g,s⟩:=w
      rw [h] at eq
      change some g=some (i,j) at eq
      cases eq;exact ⟨s,rfl⟩
  obtain ⟨s₀,pick⟩:=pick
  have leaf:=picked sc tree base
  rw [pick] at leaf
  obtain ⟨h⟩:=r.stock leaf
  have room:=r.room.down (r.roomAfter live.good hit)
  refine ⟨⟨B,X,name,top,D₀,n,r.parked,h.cell X r.span leaf,r.start,
      room.down (Nat.le_add_right _ 24),r.buf,data,fit⟩,fun s v nz=>r.received live.good hit live.state live.engine v nz,
    room,?_⟩
  intro Y buf fm _ orig init
  exact r.paid live.good hit pick h buf fm orig init


theorem Install.readout (h:Install a C u prog S B X sc x dec N R w K V M name top base len D₀ z n σ H)
    (beginAt:z=pre.length) (code:prog=bundle a pre done tail)
    (small:Small b (returnPc a z+1)) (exit:Small b done):
    ∃ τ j,Run C (env C u weights) prog ⟨σ,H⟩ (.step τ) j ∧
      Received a C u prog S B sc x dec N R w K V M base len D₀ (z+109+16) (reserve a u (seedHeap x) n)
        (returnPc a z) done σ H (FiveScan.run (task x)).winner τ ∧
      j≤seedCost x R w+effort x R w+FiveScan.reads (task x)*inspect a u.n := by
  have initial:Crew a C u prog S B sc x dec N V M name base len D₀ (z+109+16)
      (reserve a u (seedHeap x) n) σ H (seedHeap x) σ H X n:=
    ⟨h.span,h.low,h.high,h.front,h.parked,h.start,h.buf,Scratch.Clean.same H,fun _ _ _ _=>rfl,
      h.latch,h.pos,Nat.le_refl _,h.room,fun {_ _ _ _} w=>h.stock w⟩
  refine fixed beginAt code small exit
    (paidInventory (name:=name) (len:=len) (B:=B) (D₀:=D₀) h.model h.fit)
    h.regs h.engine h.wired ?_
  intro τ Y frame _ _ _ clean pin
  exact ⟨_,_,initial.pin frame pin clean⟩

#print axioms Install.readout
end Reseat
end Repair
end WordRAM.FieldCPU

