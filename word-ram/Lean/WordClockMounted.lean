import WordClockBounds
import WordClockResumed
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


/-- A prior cap-selection program and a caller-specified calendar segment are
placed before the shelter, not duplicated in the dispatch body. -/
def mounted (a:Recipe .rect (2*k) (4*k+1)) (ex:Joined.Exits) (resume halt alt:Nat)
    (endAt:Tail) (init middle extra back:List Code):=
  let front:=clockStart a ex resume halt init
  build a ex resume halt alt endAt (init++badge a.tab front++middle) extra back

variable {meterStart:Nat} {middle:List Code}

theorem mountedAt (front:List Code) (prev:front=clockStart a ex resume halt init)
    (pre:meterStart=Large.start a.tab front+33)
    (place:pc=meterStart+middle.length) (dst:done=returnPc a (pc+9)+2)
    (program:prog=mounted a ex resume halt alt endAt init middle extra back)
    (cap:Small b (done+16)) (stop:Small b alt):
    (∃post,prog=Large.program a.tab front (middle++post)) ∧
    At meterStart middle prog ∧ Location a b pc done alt prog extra:=by
  let init':=init++badge a.tab front++middle
  have body:clockStart a ex resume halt init'=Large.stop a.tab front++middle:=by
    have e:clockStart a ex resume halt init'=clockStart a ex resume halt (init++badge a.tab front)++middle:=
      WordBootWiredImage.computed_append a ex resume halt (init++badge a.tab front) middle
    have e':clockStart a ex resume halt (init++badge a.tab front)=
        clockStart a ex resume halt init++badge a.tab front:=
      WordBootWiredImage.computed_append a ex resume halt init (badge a.tab front)
    rw [e,e',←prev,wholeBadge]
  have pos:pc=pad a ex resume halt init':=by
    unfold pad
    rw [body,List.length_append,Large.stopLen,place,pre]
  have linked:prog=build a ex resume halt alt endAt init' extra back:=by
    unfold mounted at program
    unfold init'
    rw [prev]
    exact program
  have assembly:=placed pos dst linked cap stop
  unfold build WordBootWiredImage.assembled at linked
  obtain ⟨tail,eq⟩:=WordBootWiredImage.clock_layout a ex resume halt
    (meeting a ex resume halt (lead a ex resume halt init'))
    (meeting a ex resume halt (lead a ex resume halt init')+12) endAt
    (lead a ex resume halt init') (recovery (meeting a ex resume halt (lead a ex resume halt init')) alt++extra) back
  have proof:=linked.trans eq
  unfold bundle at proof
  rw [clockSame a ex resume halt init' pos,body,List.append_assoc,List.append_assoc] at proof
  exact ⟨⟨_,proof.trans (Large.stopEq ..).symm⟩,
    ⟨Large.stop a.tab front,_,by rw [Large.stopLen,pre],proof⟩,assembly⟩

theorem bridge (front:List Code) (prev:front=clockStart a ex resume halt init)
    (entry:meterStart=Large.start a.tab front+33)
    (place:pc=meterStart+middle.length) (dst:done=returnPc a (pc+9)+2)
    (program:prog=mounted a ex resume halt alt endAt init middle extra back)
    (pre:Address.static (erase prog)≤n) (cap:Small b n):
    (∃post,prog=Large.program a.tab front (middle++post)) ∧
    At meterStart middle prog ∧ Small b (meterStart+middle.length) ∧
    Location a b pc done alt prog extra ∧ done+16+35≤n ∧ alt≤n ∧
    pc+9+125≤n ∧ Small b (Large.start a.tab front+33):=by
  have wide:Small (done+16+alt) (done+16+alt):=Nat.lt_two_pow_self
  obtain ⟨_,_,p⟩:=mountedAt front prev entry place dst program
    (wide.down (Nat.le_add_right _ _)) (wide.down (Nat.le_add_left _ _))
  have total:=Nat.le_trans p.nextBound pre
  obtain ⟨linked,before,loc⟩:=mountedAt front prev entry place dst program (cap.down (by omega)) (cap.down (by omega))
  unfold returnPc at dst
  exact ⟨linked,before,cap.down (by omega),loc,by omega,by omega,by omega,cap.down (by omega)⟩

#print axioms bridge
end Campus

open Fine (schedule missFee)
variable {extra:List Code}

/-- A stopped clock returns at the real alternate PC without appending. -/
theorem Dock.empty
    (dock:Dock a C u prog S B X sc x dec N R w K (Virtual.vector V lhs rhs)
      (Virtual.prices M lhs rhs) name top base len D₀ pc (pc+9) n σ H)
    (loc:Campus.Location a b pc done alt prog extra)
    (roomDest:done+16≤n) (roomAlt:alt≤n)
    (reg:Virtual.StateOf H V M rows R w K lhs rhs N) (hit:atReg H.env .hit rows)
    (lo:31<base)
    (stamp:Large.receipt sc u x σ dec N (Virtual.vector V lhs rhs) (Virtual.prices M lhs rhs))
    (ok:Ready sc u x) (no:x.time sc=none):
    ∃ s k,Run C (env C u weights) prog ⟨σ,H⟩ (.step s) k ∧ k≤jobFee a u x R w ∧
      s.cpu.pc.val=alt ∧ x.cap=none ∧ (FiveScan.run (task x)).winner=none ∧
      WordClockMin.first x=none ∧ Scratch.Clean H s.file ∧
      Virtual.StateOf s.file V M rows R w K lhs rhs N ∧ atReg s.file.env .hit rows ∧
      ClockHome a C u prog S B base len D₀ (reserve a u (seedHeap x) (n+8)+k) σ s.cpu:=by
  obtain ⟨s,k,e,p,⟨G,_,d⟩,clean,tab,mark,home⟩:=dock.shared (weights:=weights) loc
      roomDest roomAlt reg hit lo ok stamp
  rcases d with ⟨atP,_,nc,lose,ne,_⟩|⟨_,_,_,sel,_⟩
  · exact ⟨s,k,e,p,atP,nc,lose,ne,clean,tab,mark,home⟩
  have:=no.symm.trans sel.1
  contradiction
#print axioms Dock.empty
end Reseat
end Repair
end WordRAM.FieldCPU

