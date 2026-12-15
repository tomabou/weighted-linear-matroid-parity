import WordClockMounted
import WordClockTransientNative
import WordFieldDeckShape
import WordFieldCapHold
import WordAuditLive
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


open Repair.Reseat.LabelMap (restoreLoop restoreCell)
open Agenda.Shelf.Transient (prep direct script finish widthPut)
open WordAudit.Foreign.Weave (Plot)
variable {extra:List Code}

namespace Campus

def exit (a:Recipe .rect (2*k) (4*k+1)) (done:Nat) :=
  emit (Agenda.Shelf.Transient.put (header a.tab)) (done+16+35)

theorem extent (atP:At pc (emit (Agenda.Shelf.Transient.put h) pc) prog):
    pc+551≤Address.static (erase prog):=by
  have eq:emit (Agenda.Shelf.Transient.put h) pc=
      emit (Agenda.Shelf.Transient.prep h) pc++(emit (Agenda.Shelf.Transient.direct 24 25) (pc+528)++
        (emit restoreLoop (pc+528+16)++emit Agenda.Shelf.Transient.finish (pc+528+16+5))):=by rfl
  rw [eq] at atP
  have a: (emit (Agenda.Shelf.Transient.prep h) pc).length=528:=WordAudit.Foreign.Weave.span ..
  have d: (emit (Agenda.Shelf.Transient.direct 24 25) (pc+528)).length=16:=WordAudit.Foreign.Weave.span ..
  obtain ⟨p,_⟩:=((atP.split a).2.split d).2.split (WordAudit.Foreign.Weave.span ..)
  have small:Small (pc+549) (pc+528+16+5):=Nat.lt_two_pow_self
  have place:=p.lines (show (emit restoreLoop (pc+528+16)).length=5 from WordAudit.Foreign.Weave.span ..) small
  have w:prog.getD (pc+528+16) (.ordinary .abort)=.ordinary (.le (.reg 26) (.reg 10) (pc+528+16+5)):=
    place.line 0 (by change 0<5;decide)
  have step:=Address.static_ok (erase prog) (pc+528+16)
  rw [erased,w] at step
  change 26+10+(pc+528+16+5)≤_ at step
  omega

theorem Location.restore
    (loc:Location a b pc done alt prog (Origin.upgrade++(exit a done++extra)))
    (pre:Address.static (erase prog)≤n) (cap:Small b n):
    Lines b (done+16+35) (exit a done) prog ∧ done+16+35+551≤n ∧
    At (done+16+35+551) extra prog:=by
  have len:(exit a done).length=551:=WordAudit.Foreign.Weave.span ..
  obtain ⟨p,q⟩:=(loc.more.split (show Origin.upgrade.length=35 by rfl)).2.split len
  have le:=Nat.le_trans (extent p) pre
  exact ⟨p.lines len (cap.down le),le,q⟩
#print axioms Location.restore
end Campus
end Reseat
end Repair
end WordRAM.FieldCPU
