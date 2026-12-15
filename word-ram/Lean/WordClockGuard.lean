import WordClockQuoted
import WordFieldCapDock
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

def badge (t:TensorBlocks.Table) (front:List Code):=
  (Large.stop t front).drop front.length

theorem wholeBadge (t:TensorBlocks.Table) (front:List Code):
    front++badge t front=Large.stop t front:=by
  obtain ⟨rest,eq⟩:=Large.begins t front []
  rw [Large.stopEq,List.append_nil,Large.head,List.append_assoc] at eq
  unfold badge
  rw [eq,List.drop_left]

def guarded (a:Recipe .rect (2*k) (4*k+1)) (ex:Joined.Exits) (resume halt alt:Nat)
    (endAt:Tail) (init extra back:List Code):=
  let front:=clockStart a ex resume halt init
  build a ex resume halt alt endAt (init++badge a.tab front) extra back

theorem guard (front:List Code) (prev:front=clockStart a ex resume halt init)
    (place:pc=Large.start a.tab front+33) (dst:done=returnPc a (pc+9)+2)
    (program:prog=guarded a ex resume halt alt endAt init extra back)
    (cap:Small b (done+16)) (stop:Small b alt):
    (∃post,prog=Large.program a.tab front post) ∧ Location a b pc done alt prog extra:=by
  let init':=init++badge a.tab front
  have body:clockStart a ex resume halt init'=Large.stop a.tab front:=by
    have e:clockStart a ex resume halt init'=clockStart a ex resume halt init++badge a.tab front:=
      WordBootWiredImage.computed_append a ex resume halt init (badge a.tab front)
    exact e.trans ((congrArg (fun f=>f++badge a.tab front) prev.symm).trans (wholeBadge a.tab front))
  have pos:pc=pad a ex resume halt init':=by
    unfold pad
    rw [body,Large.stopLen,place]
  have linked:prog=build a ex resume halt alt endAt init' extra back:=by
    unfold guarded at program
    unfold init'
    rw [prev]
    exact program
  have assembly:=placed pos dst linked cap stop
  refine ⟨?_,assembly⟩
  unfold build WordBootWiredImage.assembled at linked
  obtain ⟨tail,eq⟩:=WordBootWiredImage.clock_layout a ex resume halt
    (meeting a ex resume halt (lead a ex resume halt init'))
    (meeting a ex resume halt (lead a ex resume halt init')+12) endAt
    (lead a ex resume halt init') (recovery (meeting a ex resume halt (lead a ex resume halt init')) alt++extra) back
  have proof:=linked.trans eq
  unfold bundle at proof
  rw [clockSame a ex resume halt init' pos,body,List.append_assoc] at proof
  exact ⟨_,proof.trans (Large.stopEq ..).symm⟩

#print axioms guard
end Campus
end Reseat
end Repair
end WordRAM.FieldCPU

