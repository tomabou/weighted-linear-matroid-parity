import WordClockInitialDeck
import WordClockPlant
import WordSenderReach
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

open WordAudit.Foreign.Weave (OnHeader)
open StencilStartup (directory)
variable {ok:Source.Good t sc u (boot t sc u)}

theorem stationary (blank:∀i,x.line.mark i=none) : x.pre=x:=by
  have no (i:Nat):Sweeper.probe x.line i=x.line:=by
    cases e:x.line.desk.s.prev (x.line.desk.s.g.block i) with
    | none=>rw [Sweeper.probe,Sweeper.choose,e]
    | some k=>simp [Sweeper.probe,Sweeper.choose,e,blank]
  have scan (ls:List Nat): Sweeper.scan x.line ls=x.line:=by
    induction ls with
    | nil=>rfl
    | cons i is ih=>rw [Sweeper.scan,no,ih]
  unfold Sheet.pre Sweeper.sweep
  rw [scan]

theorem exactStart (big:4≤u.m) (even:u.m%2=0) (legal:u.Legal) (ok:Source.Good t sc u (boot t sc u)):
    let x:=(seed ok).x
    x.pre=x ∧ ReadyClock sc u x ∧ WordClockMin.first x=none ∧
    ∀i,role x i=.plus ∨ role x i=.idle := by
  intro x
  obtain ⟨_,z,q,e⟩:=Cold.empty t sc u (Source.clean u (boot t sc u))
  exact ⟨stationary z,⟨(seed ok).ok,Signed.seeded big even legal ok⟩,q,fun i=>(e i).1⟩

theorem coldDock (big:4≤u.m) (even:u.m%2=0) (legal:u.Legal)
    (ok:Source.Good a.tab sc u (boot a.tab sc u))
    (old:Gauss.Result a.tab u B b n' (seed ok).x.line X)
    (on:OnHeader σ X (directory a.tab u.n) (physical u.n)) (up:n'≤n)
    (shown:Arena.Shown C B a.tab (physical u.n) (directory a.tab u.n) X σ n)
    (start:Start prog u (pack B X h) n) (size:pc+9+125≤n)
    (engine:Engine sc u H dec K N R w V M)
    (room:Small b (reserve a u (seedHeap (seed ok).x) (n+8)))
    (latch:index σ 27=baseAt (directory a.tab u.n) (physical u.n))
    (regs:σ.pc.val=pc ∧ index σ 8=firstNode (seedHeap (seed ok).x) (index σ 27) 0)
    (wired:Heap.Seed.Wired sc u (seed ok).x dec N V M (pair sc (seed ok).x) σ
      (seedHeap (seed ok).x) (index σ 27) 0 0)
    (deck:Deck sc u (seed ok).x dec N V M (directory a.tab u.n) (index σ 27) (spanLen (seed ok).x) σ):
    Dock a C u prog (Gauss.Base u B) B X sc (seed ok).x dec N R w K V M id
      (PortController.span u) (index σ 27) (spanLen (seed ok).x) (directory a.tab u.n)
      pc (pc+9) n σ H:=by
  have cap:Small b n:=room.down (Nat.le_trans (Nat.le_add_right n 8) (Nat.le_add_right _ _))
  have r:ReadyClock sc u (seed ok).x:=(exactStart big even legal ok).2.1
  have initial:=bay r.1 rfl legal old on up start cap
  rw [latch] at regs wired deck ⊢
  have bound:=old.2.2.1
  have post:Start prog u (pack B X pc) n:=
    ⟨⟨by change pc≤n;omega,start.moves.2⟩,start.prog,start.rows,start.pairs,start.columns⟩
  refine ⟨old.2.2.2,initial.fit,initial.span,initial.low,?_,initial.front,shown,post,
    old.2.1,latch,size,room,Deck.archive r initial.data deck,regs,engine,wired⟩
  have:=initial.high
  omega

#print axioms exactStart
#print axioms coldDock
end SeedStage
end Reseat
end Repair
end WordRAM.FieldCPU

