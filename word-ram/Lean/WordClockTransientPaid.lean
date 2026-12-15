import WordClockTransientRecover
import WordClockTransientSite
import WordClockCarouselTax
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



open WordAudit.Foreign.Weave (OnHeader Capped emit)
open WordAudit.Clock.Agenda.Shelf (Atlas)
open WordAudit.Clock.Agenda.Shelf.Transient (Vault safe vault Keep)
open Native.Low32.Deck (Given)
open FieldCPU.Trie (rootAt startAt)
variable {G:Nat}


local notation "NN" => physical u.n
local notation "hh₀" => header a.tab
local notation "baseIx" => Agenda.Shelf.cells D₀ NN
local notation "stash₀" => Agenda.Shelf.Transient.put hh₀
local notation "due₀" => Agenda.Shelf.Transient.cost NN


open Fine (schedule missFee)
variable {extra:List Code}
open WordBootAuxCPU (atPC)
open Agenda.Carousel (calendar)

/-- Restoring the temporary template is part of the calendar, not an extra event. -/
def countdown (u:Input F P) (x:Sheet F P) (r w:Nat):=
  calendar u x r w-Agenda.Shelf.Transient.cost (physical u.n)

theorem Dock.advancePaid
    (dock:Dock a C u prog S B X sc x.pre dec N R w K (Virtual.vector V lhs rhs)
      (Virtual.prices M lhs rhs) name top base len D₀ pc (pc+9) n σ H)
    (loc:Campus.Location a b pc done alt prog (Origin.upgrade++(Campus.exit a done++extra)))
    (reg:Virtual.StateOf H V M rows R w K lhs rhs N) (hit:atReg H.env .hit rows)
    (lo:31<base)
    (stamp:Large.receipt sc u x.pre σ dec N (Virtual.vector V lhs rhs) (Virtual.prices M lhs rhs))
    (en:Enabled a.tab sc u x) (step:Debit v D y E g) (track:Tracked u x D) (ticks:g.ticks=1)
    (inv:Invoice F P)
    {W₀:Nat} (input:WordSize.Axis.Integers sc u W₀)
    (main:WordSize.maxPrice u W₀≤K) (advance:v.step=some y)
    (cover:WordRoll.Covers dec (grand u))
    (space:Linear.RoomFor b 4 1 K w 1 1) (sm:Small b (rows+1)) (lowSize:Small b 66)
    (fit:rows≤52*physical u.n) (dim:w≤4*grand u)
    (hi:40<hh₀) (layout:D₀=hh₀+8+3*NN)
    (src:X.ix (hh₀+5)+NN=D₀) (high:D₀+105*NN≤X.ix (hh₀+1))
    (tailBound:base+2*len≤D₀+103*NN)
    (room:Small b (reserve a u (seedHeap x.pre) (n+8) +
      (clockBank a u (missFee u R w) x + schedule a u x inv R w + inspect a u.n +
          clockPrice a u (missFee u R w)*eventSlots inv+24) + due₀))
    (large:Small b (D₀+105*NN)) (saved:Vault σ D₀ NN (grand u)):
    ∃ s:Machine b f, ∃ h t Z V' M' τ q Y,Run C (env C u weights) prog
      ⟨σ,H⟩ (.step ⟨τ,Z⟩) (h+t+q) ∧
      t≤Origin.fee R w rows ∧
      TripleTable Z V' M' (rows+1) R w K ∧ Origin.ReadyAt Z (rows+1) ∧ Low32.Const Z.env ∧
      Z.main .gram=(put s.file.main .gram 13 0 1 rows) .gram ∧ get Z.main .gram 13 0 1=rows ∧
      Bias.Focused sc u y V' M' dec (rows+1) rows ∧
      Stitch.Resident sc (Ground u) V' M' dec (rows+1) rows (WordClockMin.o y) ∧
      (∀l<rows,V' l=V l ∧ M' l=M l) ∧
      q≤due₀ ∧ τ.pc.val=done+16+35+551 ∧
      Buffer a.tab S NN (width u.n) D₀ Y ∧
      Start prog u (pack B Y τ.pc.val) (reserve a u (seedHeap x.pre) (n+8)+h+q) ∧
      lower b C (pack B Y τ.pc.val)=τ ∧ Atlas τ D₀ NN (grand u) ∧
      (∃val,Selected sc x.pre τ val) ∧ At (done+16+35+551) extra prog ∧
      (∀i,31<i→Small b i→(i<base ∨ base+2*len≤i)→(i<D₀+42*NN ∨ D₀+44*NN≤i)→index τ i=index σ i) ∧
      Scratch.Clean H s.file ∧
      countdown u x.pre R w+(h+t+q)+owed a u x R w inv+clockBank a u (missFee u R w) y ≤
        clockBank a u (missFee u R w) x + schedule a u x inv R w + inspect a u.n +
          clockPrice a u (missFee u R w)*eventSlots inv+24:=by

  have init:=dock.start.prog
  have cap:Small b n:=dock.room.down (by unfold reserve;omega)
  obtain ⟨post,endPC,after⟩:=loc.restore init cap
  have next:=Nat.le_trans loc.nextBound init
  obtain ⟨s,h,t,Z,V',M',run,cut,table,atRow,cst,gg,ptr,focus,res,old,exit,⟨val,sel⟩,home,clean,bill⟩:=
    dock.paid (weights:=weights) loc (by omega) (by omega) reg hit lo stamp en step track ticks
      inv input main advance cover space sm lowSize fit dim
  have pre:index σ (hh₀+5)+NN=D₀:=by
    have pos:0<NN:=by obtain ⟨_,ax,_⟩:=saved.saved;have:=ax.okay;have:=ax.small;omega
    rw [dock.shown.keep _ (large.down (by omega)) (by unfold Arena.pinned;omega),src]
  have roof:D₀+105*NN≤index σ (hh₀+1):=by
    have pos:0<NN:=by obtain ⟨_,ax,_⟩:=saved.saved;have:=ax.okay;have:=ax.small;omega
    rw [dock.shown.keep _ (large.down (by omega)) (by unfold Arena.pinned;omega)]
    exact high
  have head:hh₀+5<base:=by
    have:=dock.low
    have pos:0<NN:=by obtain ⟨_,ax,_⟩:=saved.saved;have:=ax.okay;have:=ax.small;omega
    omega
  obtain ⟨τ,q,Y,path,pay,here,buf,startAt,eq,view,chosen,_,keep⟩:=
    restoreAt (C:=C) (H:=Z) (I:=env C u weights) post exit hi layout pre roof head
      tailBound (room.down (by omega)) large (by rw [Agenda.Shelf.Transient.widthPut];unfold reserve;omega)
      saved home sel
  rw [Agenda.Shelf.Transient.widthPut] at here
  refine ⟨s,h,t,Z,V',M',τ,q,Y,run.append path,cut,table,atRow,cst,gg,ptr,focus,res,old,
    pay,here,buf,startAt,eq,view,⟨val,chosen⟩,after,keep,clean,?_⟩
  have lowerBound:due₀≤calendar u x.pre R w:=by
    dsimp only [calendar,Agenda.Shelf.Transient.cost]
    omega
  unfold countdown;omega
#print axioms Dock.advancePaid
end Reseat
end Repair
end WordRAM.FieldCPU
