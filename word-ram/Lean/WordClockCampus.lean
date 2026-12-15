import WordClockAssemble
import WordClockHome
import WordClockInstallBill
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

def pad (a:Recipe .rect (2*k) (4*k+1)) (ex:Joined.Exits) (resume halt:Nat) (init:List Code):=
  (clockStart a ex resume halt init).length

def lead (a:Recipe .rect (2*k) (4*k+1)) (ex:Joined.Exits) (resume halt:Nat) (init:List Code):=
  let p:=pad a ex resume halt init
  init++place shelter p (p+9)

def build (a:Recipe .rect (2*k) (4*k+1)) (ex:Joined.Exits) (resume halt alt:Nat)
    (endAt:Tail) (init extra back:List Code):=
  assembled a ex resume halt alt endAt (lead a ex resume halt init) extra back

theorem entry (p:Nat) (ready:pc=(pre:List Code).length)
    (h:List Code) (shape:h=pre++place shelter pc (pc+9))
    (code:prog=bundle a h p tail):
    Site prog shelter pc (pc+9) ∧ pc+9=h.length:=by
  constructor
  · apply At.site
    exact ⟨pre,image a h.length p++tail,ready,by rw [code,bundle,shape,List.append_assoc]⟩
  rw [shape,List.length_append,←ready,placeLen];rfl

theorem clockSame (a:Recipe .rect (2*k) (4*k+1)) (ex:Joined.Exits) (resume halt:Nat) (init:List Code)
    (pos:pc=pad a ex resume halt init):
    clockStart a ex resume halt (lead a ex resume halt init)=
    clockStart a ex resume halt init++place shelter pc (pc+9):=by
  subst pc
  exact WordBootWiredImage.computed_append a ex resume halt init _

structure Location (a:Recipe .rect (2*k) (4*k+1)) (b pc done alt:Nat) (prog extra:List Code):Prop where
  park:Site prog shelter pc (pc+9)
  joined:∃pre tail,pc+9=pre.length ∧ prog=bundle a pre done tail
  cap:Small b (returnPc a (pc+9)+1)
  jump:Lines b (returnPc a (pc+9)+1) [.ordinary (.jump (done+12))] prog
  way:RouteTo b done alt prog
  more:At (done+16) extra prog

theorem placed (pos:pc=pad a ex resume halt init) (dst:done=returnPc a (pc+9)+2)
    (program:prog=build a ex resume halt alt endAt init extra back)
    (cap:Small b (done+16)) (stop:Small b alt):
    Location a b pc done alt prog extra:=by
  have same:=clockSame a ex resume halt init pos
  let pre:=clockStart a ex resume halt (lead a ex resume halt init)
  have len:pc+9=pre.length:=by
    unfold pre
    rw [same,List.length_append,placeLen]
    exact congrArg (·+9) pos
  have region:done=meeting a ex resume halt (lead a ex resume halt init):=by
    rw [dst,len];rfl
  have sm:Small b (meeting a ex resume halt (lead a ex resume halt init)+16):=region ▸ cap
  have e:=WordBootWiredImage.assembledAt alt endAt extra back sm stop
  obtain ⟨⟨tail,eq⟩,room,jump,route,more⟩:=e
  have eq':prog=bundle a pre done tail:=by rw [program,region];exact eq
  have head:=entry done (pre:=clockStart a ex resume halt init) pos pre same eq'
  refine ⟨head.1,⟨pre,tail,len,eq'⟩,?_,?_,?_,?_⟩
  · rw [len];exact room
  · rw [len,region,program];exact jump
  · rw [region,program];exact route
  rw [region,program];exact more

#print axioms placed
end Campus
end Reseat
end Repair
end WordRAM.FieldCPU

