import WordClockPatrol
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

def Ended (a:Recipe .rect (2*k) (4*k+1)) (C:Codec F f) (u:Input F P) (prog:List Code)
    (S:FiveStore.Store F) (B:Ctrl F P) (x:Sheet F P)
    (base len D₀ pc fuel retPc done:Nat) (old:State b f) (H₀:File b)
    (result:Option Key) (s:Machine b f) :=
  ∃ X n, Buffer a.tab S (physical u.n) (width u.n) D₀ X ∧
    Start prog u (pack B X pc) n ∧ n≤fuel ∧ base+2*len≤X.ix (header a.tab+1) ∧
    Scratch.Clean H₀ s.file ∧
    match result with
    | none=>s.cpu.pc.val=done ∧ index s.cpu 4=0 ∧ Parked C B X a.tab (physical u.n) D₀ n s.cpu ∧
      Kept old s.cpu base len
    | some g=>s=state C s.file (pack B X (retPc+1)) ∧ X.mem 1=FiveScan.lookup (task x) g ∧
      X.mem 1≠0 ∧ (∀i,27≤i→Small b i→(i<base ∨ base+2*len≤i)→X.ix i=index old i)

theorem Crew.empty
    (r:Crew a C u prog S B sc x dec N V M name base len D₀ pc fuel old H₀ tree σ H X n)
    (move:Nudge σ τ) (pos:τ.pc.val=done) (no:index τ 4=0) :
    Ended a C u prog S B x base len D₀ pc fuel retPc done old H₀ none ⟨τ,H⟩ := by
  have:=r.span.lo
  have nat:n≤fuel:=Nat.le_trans (Nat.le_add_right _ _) r.funds
  refine ⟨X,n,r.buf,r.start,nat,r.high,r.clean,pos,no,
    ⟨?_,move.data.trans r.parked.data,move.out.trans r.parked.out,?_,?_,?_⟩,?_⟩
  · intro i cap h q
    exact (move.keep i cap (by omega) (by omega)).trans (r.parked.fixed i cap h q)
  · intro i cap h;rw [move.keep i cap (by omega) (by omega)];exact r.parked.low i cap h
  · intro i l t
    exact (move.keep _ (r.span.cap.down (by omega)) (by omega) (by omega)).trans (r.parked.saved i l t)
  · exact (move.keep _ (r.span.cap.down (by omega)) (by omega) (by omega)).trans r.parked.count
  intro i l cap outside
  exact (move.keep _ cap (by omega) (by omega)).trans (r.kept i l cap outside)

theorem Crew.found
    (r:Crew a C u prog S B sc x dec N V M name base len D₀ pc fuel old H₀ tree σ H X n)
    (good:Good (earlier (task x)) (FiveScanFast.series (task x)) tree)
    (hit:headKey tree=some g₀)
    (v:Answer C a u S B (visible X σ) x g₀ H D₀ retPc miss prog pc n s)
    (nz:FiveScan.lookup (task x) g₀≠0):
    Ended a C u prog S B x base len D₀ pc fuel retPc done old H₀ (some g₀) s := by
  obtain ⟨Y,buf,fm,read,fixed,pre,rfl⟩:=v
  rw [ite_eq_right nz]
  exact ⟨Y,ceiling a u n,buf,pre,Nat.le_trans (Nat.le_add_right _ 24) (r.roomAfter good hit),
    r.upper fm,r.clean,rfl,read,fun e=>nz (read.symm.trans e),
    fun i l cap outside=>(fixed i l).trans ((viewIx _ _ _ l cap).trans (r.kept i l cap outside))⟩

theorem inventory (data:WordField.Model x.line name top S) (fit:top≤physical u.n) :
    Inventory a C u prog S sc x dec N R w K V M base z done
      (patrol a C u prog S B sc x dec N V M name base len D₀ (z+109+16) fuel old H₀)
      (Ended a C u prog S B x base len D₀ (z+109+16) fuel (returnPc a z) done old H₀):=by
  constructor
  · intro tree σ H on; obtain ⟨_,_,r⟩:=on.control;exact r.pos
  · intro tree σ τ H on _ change pos no;obtain ⟨_,_,r⟩:=on.control
    exact r.empty change pos no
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
      room.down (Nat.le_add_right _ 24),r.buf,data,fit⟩,fun s v nz=>r.found live.good hit v nz,
    room,?_⟩
  intro Y buf fm _ orig init
  exact r.paid live.good hit pick h buf fm orig init

#print axioms inventory
end Reseat
end Repair
end WordRAM.FieldCPU

