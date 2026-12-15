import WordClockGuard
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


namespace Campus
open WordBootWiredImage (assembled meeting clockStart Tail)
variable {ex:Joined.Exits} {resume halt:Nat} {init extra back:List Code} {endAt:Tail}

theorem separated (p:ParityCode.Program) (i j:Nat) (lt:i<j):
    Address.span (p.getD i .abort)+Address.span (p.getD j .abort)≤Address.static p:=by
  induction p generalizing i j with
  | nil=>simp [List.getD,Address.span,Address.static]
  | cons x xs ih=>
    change _≤Address.span x+Address.static xs
    cases j with
    | zero=>omega
    | succ j=>
      cases i with
      | zero=>exact Nat.add_le_add_left (Address.static_ok xs j) _
      | succ i=>exact Nat.le_trans (ih i j (by omega)) (Nat.le_add_left _ _)

theorem Location.nextBound (h:Location a b pc done alt prog extra):
    done+51+alt≤Address.static (erase prog):=by
  have bound:=separated (erase prog) (done+7) (done+11) (by omega)
  have a:prog.getD (done+7) (.ordinary .abort)=.ordinary (.le (.reg 31) (.reg 10) alt):=
    h.way.branch.line 0 (show 0<1 by decide)
  have c:prog.getD (done+11) (.ordinary .abort)=.ordinary (.jump (done+16)):=
    h.way.join.line 0 (show 0<1 by decide)
  rw [erased,erased,a,c] at bound
  change 31+10+alt+(done+16)≤_ at bound
  omega

theorem derive (front:List Code) (prev:front=clockStart a ex resume halt init)
    (place:pc=Large.start a.tab front+33) (dst:done=returnPc a (pc+9)+2)
    (program:prog=guarded a ex resume halt alt endAt init extra back)
    (pre:Address.static (erase prog)≤n) (cap:Small b n):
    (∃post,prog=Large.program a.tab front post) ∧ Location a b pc done alt prog extra ∧
    done+16+35≤n ∧ alt≤n ∧ (pc+9)+125≤n ∧ Small b (Large.start a.tab front+33):=by
  have wide:Small (done+16+alt) (done+16+alt):=Nat.lt_two_pow_self
  obtain ⟨_,p⟩:=guard front prev place dst program
    (wide.down (Nat.le_add_right _ _)) (wide.down (Nat.le_add_left _ _))
  have total:=Nat.le_trans p.nextBound pre
  obtain ⟨linked,loc⟩:=guard front prev place dst program (cap.down (by omega)) (cap.down (by omega))
  unfold returnPc at dst
  exact ⟨linked,loc,by omega,by omega,by omega,cap.down (by omega)⟩

#print axioms derive
end Campus
end Reseat
end Repair
end WordRAM.FieldCPU

