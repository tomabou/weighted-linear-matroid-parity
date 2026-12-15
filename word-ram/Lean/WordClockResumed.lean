import WordFieldCapFolder
import WordClockQuoted
import WordBiasEngaged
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

variable {rows hitPc:Nat} {lhs rhs:Nat→Nat}


open Native.Low32.Salary.Roster.Journal.Meter
open WordClockMin (bid)
variable {dest alt:Nat}


open Fine (schedule missFee)
variable {extra:List Code}


open WordBootAuxCPU (atPC)
variable {bottom roof:Nat}

/-- Construct the dispatch dock *after* prior receipt and calendar generation. -/
theorem Dock.localized
    (model:WordField.Model x.line name top S) (fit:top≤physical u.n)
    (span:Span b (seedHeap x) base len) (low:D₀+physical u.n*9≤base)
    (high:base+2*len≤X.ix (header a.tab+1))
    (front:header a.tab≤D₀) (shown:Arena.Shown C B a.tab (physical u.n) D₀ X σ n)
    (start:Start prog u (pack B X pc) n)
    (buf:Buffer a.tab S (physical u.n) (width u.n) D₀ X)
    (latch:index σ 27=base) (size:(pc+9)+125≤n)
    (room:Small b (reserve a u (seedHeap x) (n+8)))
    (stock:Localized sc u x dec N V M name base len n σ (seedHeap x) bottom roof)
    (left:bottom≤base) (right:base+2*len≤roof)
    (regs:σ.pc.val=pc ∧ index σ 8=firstNode (seedHeap x) base 0)
    (engine:Engine sc u H dec K N R w V M)
    (wired:Wired sc u x dec N V M (pair sc x) σ (seedHeap x) base 0 0):
    Dock a C u prog S B X sc x dec N R w K V M name top base len D₀ pc (pc+9) n σ H:=
  ⟨model,fit,span,low,high,front,shown,start,buf,latch,size,room,
    stock.carry span left right (fun _ _ _ _=>rfl) (Nat.le_refl n),regs,engine,wired⟩

/-- Tick case: no fresh cap scan or uncharged read between the calendar and origin update. -/
theorem Dock.resumed
    (dock:Dock a C u prog S B X sc x.pre dec N R w K (Virtual.vector V lhs rhs)
      (Virtual.prices M lhs rhs) name top base len D₀ pc (pc+9) n σ H)
    (loc:Campus.Location a b pc done alt prog (Origin.upgrade++extra))
    (roomDest:done+16+35≤n) (roomAlt:alt≤n)
    (reg:Virtual.StateOf H V M rows R w K lhs rhs N) (hit:atReg H.env .hit rows)
    (lo:31<base)
    (stamp:Large.receipt sc u x.pre σ dec N (Virtual.vector V lhs rhs) (Virtual.prices M lhs rhs))
    (en:Enabled a.tab sc u x) (step:Debit v D y E g) (track:Tracked u x D) (ticks:g.ticks=1)
    (inv:Invoice F P)
    {W₀:Nat} (input:WordSize.Axis.Integers sc u W₀)
    (main:WordSize.maxPrice u W₀≤K) (advance:v.step=some y)
    (cover:WordRoll.Covers dec (grand u))
    (space:Linear.RoomFor b 4 1 K w 1 1) (sm:Small b (rows+1)) (lowSize:Small b 66):
    ∃ s:Machine b f, ∃ h t Z V' M',Run C (env C u weights) prog
      ⟨σ,H⟩ (.step (atPC s.cpu Z (done+16+35))) (h+t) ∧
      t≤Origin.fee R w rows ∧
      TripleTable Z V' M' (rows+1) R w K ∧ Origin.ReadyAt Z (rows+1) ∧ Low32.Const Z.env ∧
      Z.main .gram=(put s.file.main .gram 13 0 1 rows) .gram ∧ get Z.main .gram 13 0 1=rows ∧
      Bias.Focused sc u y V' M' dec (rows+1) rows ∧
      Stitch.Resident sc (Ground u) V' M' dec (rows+1) rows (WordClockMin.o y) ∧
      (∀l<rows,V' l=V l ∧ M' l=M l) ∧
      (go s.cpu (done+16+35)).pc.val=done+16+35 ∧
      (∃val,Selected sc x.pre (go s.cpu (done+16+35)) val) ∧
      ClockHome a C u prog S B base len D₀
        (reserve a u (seedHeap x.pre) (n+8)+h) σ (go s.cpu (done+16+35)) ∧
      Scratch.Clean H s.file ∧
      h+t+owed a u x R w inv+clockBank a u (missFee u R w) y ≤
        clockBank a u (missFee u R w) x + schedule a u x inv R w + inspect a u.n +
          clockPrice a u (missFee u R w)*eventSlots inv+24+Origin.fee R w rows:=by
  obtain ⟨s,h,run,⟨G,_,d⟩,clean,_,_,home,pay⟩:=
    dock.priced (x:=x) (v:=v) (weights:=weights) loc (by omega) roomAlt
      reg hit lo stamp step track en.legal ticks inv
  have small:n≤reserve a u (seedHeap x.pre) (n+8)+h:=by unfold reserve;omega
  obtain ⟨_,Z,t,V',M',append,cut,table,atRow,cst,g,ptr,focus,exactRow,old,exit,sel⟩:=
    Origin.engaged (C:=C) (I:=env C u weights) en input main advance step
      (Nat.lt_of_lt_of_eq (by decide:0<1) ticks.symm) loc.more
      (dock.room.down (by unfold reserve;omega)) d cover space sm lowSize
  refine ⟨s,h,t,Z,V',M',run.append append,cut,table,atRow,cst,g,ptr,focus,exactRow,old,exit,sel,?_,clean,by omega⟩
  obtain ⟨Y,buf,startAt,above,shown,kept⟩:=home
  exact ⟨Y,buf,⟨⟨Nat.le_trans (Nat.le_of_eq exit) (Nat.le_trans roomDest small),startAt.moves.2⟩,
      startAt.prog,startAt.rows,startAt.pairs,startAt.columns⟩,above,
      ⟨shown.keep,shown.data,shown.out,shown.low⟩,kept⟩
#print axioms Dock.localized
#print axioms Dock.resumed
end Reseat
end Repair
end WordRAM.FieldCPU

