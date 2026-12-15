import WordFieldCapCarry
import WordClockStable
import WordFieldCapKeep
import WordFieldRange
import WordClockCapFund
import WordFieldRosterSides
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 550000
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



open Probe (set set_ok set_index setpc)





open FieldCPU.Trie (indexAt)




variable {lhs rhs:Nat→Nat} {rows:Nat}

theorem Backed.keep (p:Backed file U) (price:Virtual.StateOf file V M rows r w₀ K lhs rhs m)
    (hit:atReg file.env .hit rows) (small:Small b 8) :
    Virtual.StateOf U V M rows r w₀ K lhs rhs m ∧ atReg U.env .hit rows := by
  obtain ⟨G,same,aux,br,bw,mark,clean⟩:=p
  have gr (a:Bank) (ne:a≠Bank.gram) (i j k:Nat):get G.main a i j k=get file.main a i j k:=by
    unfold get;rw [same a ne]
  have data:Virtual.StateOf G V M rows r w₀ K lhs rhs m:=by
    refine ⟨⟨?_,?_,by rw [aux];exact price.store.aux,?_,price.store.norm,price.store.size⟩,
      ⟨price.tags.slots,?_,?_,?_⟩,by rw [aux];exact price.aux⟩
    · unfold atReg;rw [br];exact price.store.br
    · unfold atReg;rw [bw];exact price.store.bw
    · intro i hi;rw [gr _ (by decide)];exact price.store.main i hi
    · intro i lo hi;rw [gr _ (by decide)];exact price.tags.flags i lo hi
    · intro i lo hi;rw [gr _ (by decide)];exact price.tags.left i lo hi
    intro i lo hi;rw [gr _ (by decide)];exact price.tags.right i lo hi
  refine ⟨clean.stateOf data small,clean.reg _ _ ?_ (by decide) (by decide) (by decide)⟩
  unfold atReg;rw [mark];exact hit

#print axioms Backed.keep
end Large
end Meter
end Roster.Journal
end Salary
end WordRAM.Native.Low32
