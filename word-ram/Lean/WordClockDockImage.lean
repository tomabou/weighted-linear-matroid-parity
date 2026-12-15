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

open Arena (Shown liftTape)


open WordBootStitch (clockStart)
variable {ex:Joined.Exits} {resume stopAt hit more:Nat} {init toContact back:List Code}

def parkPC (a:Recipe .rect (2*k) (4*k+1)) (ex:Joined.Exits)
    (resume stopAt:Nat) (init:List Code):= (clockStart a ex resume stopAt init).length

def dockInit (a:Recipe .rect (2*k) (4*k+1)) (ex:Joined.Exits)
    (resume stopAt:Nat) (init:List Code):=
  let p:=parkPC a ex resume stopAt init
  init++place shelter p (p+9)

def machine (a:Recipe .rect (2*k) (4*k+1)) (ex:Joined.Exits) (resume stopAt done hit more:Nat)
    (init toContact back:List Code) :=
  WordBootStitch.code a ex resume stopAt done hit more (dockInit a ex resume stopAt init) toContact back

theorem arrange (a:Recipe .rect (2*k) (4*k+1)) (ex:Joined.Exits) (resume stopAt done hit more:Nat)
    (init toContact back:List Code) :
    let p:=parkPC a ex resume stopAt init
    let prog:=machine a ex resume stopAt done hit more init toContact back
    Site prog shelter p (p+9) ∧ ∃ pre tail,p+9=pre.length ∧ prog=bundle a pre done tail:=by
  intro p prog
  obtain ⟨tail,eq⟩:=WordBootStitch.clock_layout a ex resume stopAt done hit more
    (dockInit a ex resume stopAt init) toContact back
  let head:=clockStart a ex resume stopAt init
  let pre:=head++place shelter p (p+9)
  have e:clockStart a ex resume stopAt (dockInit a ex resume stopAt init)=pre:=
    WordBootBack.append a ex resume stopAt init _
  have endAt:p+9=pre.length:=by
    rw [List.length_append,placeLen];rfl
  rw [e] at eq
  refine ⟨?_,pre,tail,endAt,eq⟩
  apply At.site
  refine ⟨head,image a pre.length done++tail,rfl,?_⟩
  unfold prog machine
  rw [eq,bundle,show pre=head++place shelter p (p+9) by rfl,List.append_assoc]

theorem Dock.clock
    (h:Dock a C u (machine a ex resume stopAt done hit more init toContact back)
      S B X sc x dec N R w K V M name top base len D₀ pc (pc+9) n σ H)
    (start:pc=parkPC a ex resume stopAt init)
    (small:Small b (returnPc a (pc+9)+1)) (exit:Small b done):
    let prog:=machine a ex resume stopAt done hit more init toContact back
    ∃σ' τ j,Run C (env C u weights) prog ⟨σ,H⟩ (.step τ) j ∧
      (∀i,27≤i→Small b i→index σ' i=index σ i) ∧
      Ended a C u prog S B x base len D₀ (pc+9+109+16) (reserve a u (seedHeap x) (n+8))
        (returnPc a (pc+9)) done σ' H (FiveScan.run (task x)).winner τ ∧
      j≤9+seedCost x R w+effort x R w+FiveScan.reads (task x)*inspect a u.n := by
  subst pc
  obtain ⟨site,pre,tail,first,eq⟩:=arrange a ex resume stopAt done hit more init toContact back
  exact h.launch site first eq small exit

#print axioms Dock.clock
end Reseat
end Repair
end WordRAM.FieldCPU

