import WordFieldCapCost
import WordClockCapFund
import WordFieldRosterSides
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 700000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)






namespace Roster.Journal
open Ingest (Config Incoming Same bit)
open PortEpoch.Physical.Sparse (reals hitCuts)
open WordOrbit.Packed (flip)
open Source (contactAt)
open ParityConnectGate (turn swapGate popLength)
open ParityBud (ends pop)
open ParityPeelPass (Gate)
open ParityBare (stay)
variable {H : Harvest F P} {B : List Nat} {routes : Nat→List Nat}

open ParityLayout (dr dc)
open WordOrbit.Packed (Dense renew)

variable {c : Cursor sc u}

open Codegen (Billable)
open Flat (atAxis)
variable {d p q l : Nat} {e a₀ a₁ : Expr} {xs ys : List Nat} {f : Nat→Nat} 



open Carry.Switch.Residual (Dues)
variable {N : Nat}



variable {g z' : Mem b} {e₀ e₁ : Expr} {k' : Nat}

open WordOrbit.Stamp (Patch Birth rest charge)
variable {W : Books P} {loss : Option Nat} {gate : Option (Birth F P)}

open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open WordBootAuxCPU (atPC)
variable {f₀ : Nat} {C : Codec F f₀} {I : InputROM b f₀} {σ : Ordinary.State b f₀}
    {file : File b} {prog : List Code} {pc : Nat}
open PortBill (physical)
open WordRelative.Source (Reach)
open Chrono Chrono.Tint ParityUnits
variable {tick : WordAudit.Tick F P} {rel : Bool}
namespace Meter
open WordClockMin (falling)
open Ingest (dir)
open Alarm (capLegs)
open WordAudit.Clock.Cap (queue)
variable {e₂ : Expr}
open Flat.Trie
open Probe (index Lines)
open WordAudit.Clock.Cap (Mirrored View)
variable {A D₀:Nat→Nat} {base root:Nat} {τ:Ordinary.State b f₀}

open Alarm (Ground Label)
open WordClockMin (role hgt)
variable {V:Store} {M:Nat→Int} {dec:Coord→Option Nat}


namespace Large
open FieldCPU.Trie (Open project rootAt startAt Board)
open FieldCPU (link Start state)
open FieldCPU.Gauss (high arena)
open StencilPort (header)
open RollCode (pack)
variable {J:PortChart.Job F P} {X:RollCode.Tape F} {orig:ParityCode.Ctrl F P}
    {front back:List Code} {weights:Ix b→Word b}


open WordAudit.Clock.Cap (Engine)
variable {w₀ K alt:Nat} {U:File b}

open Alarm (ReadyClock)

open FiveIndexCost (depth)


open WordRelative.Signed WordRelative.Source

theorem swept (en:Enabled T sc u x) (step:Debit a D y E bill) (ticks:bill.ticks=1)
    (s:Supply h N x A D₀) (act:Accounts sc u x V M dec m A D₀) :
    ReadyClock sc u x.pre ∧ Supply h N x.pre A D₀ ∧ Accounts sc u x.pre V M dec m A D₀ := by
  have ready:ReadyClock sc u x.pre ∧ x.pre.line.desk.s=x.line.desk.s ∧
      x.pre.line.desk.shelf.axes=x.line.desk.shelf.axes ∧ bases x.pre.line.desk=bases x.line.desk := by
    have pre:=WordRelative.Signed.reached en.big en.even en.legal en.reached
    cases step.event with
    | edit | join | rise => contradiction
    | pulse c trail _ _ =>exact ⟨⟨a.before c,pre.sweep trail⟩,trail.structural.1,trail.structural.2.2.2.1,sweep trail⟩
    | release c trail _ _ _ _ _ _ _ =>exact ⟨⟨a.before c,pre.sweep trail⟩,trail.structural.1,trail.structural.2.2.2.1,sweep trail⟩
  obtain ⟨pre,str,eq,br⟩:=ready
  have nb : number x.pre.line.desk=number x.line.desk := by
    funext i
    unfold number
    rw [str,eq]
  refine ⟨pre,⟨?_,?_,nb.symm ▸ s.blocks,s.indices,?_,s.bound,s.count,?_,?_⟩,⟨?_,?_⟩⟩
  · unfold bases at br
    obtain ⟨be,ne⟩:=Prod.mk.inj br
    unfold Placed
    rw [be,ne];exact s.journal
  · obtain ⟨f,hf,read⟩:=s.view
    exact ⟨_,hf,by rw [eq,str];exact read⟩
  · rw [eq];exact s.room
  · unfold WordClockMin.role;rw [eq,str];exact s.first
  · exact s.last
  · unfold WordClockMin.role hgt WordClockMin.o;rw [eq,str];exact act.plus
  · exact act.raw

#print axioms swept
end Large
end Meter
end Roster.Journal
end Salary
end WordRAM.Native.Low32
