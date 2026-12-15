import WordFieldCapHold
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



open Probe (set set_ok set_index setpc)





open FieldCPU.Trie (indexAt)



open FieldCPU (erase erased plain)
theorem adjacent (p:ParityCode.Program) (k:Nat) :
    WordRAM.Address.span (p.getD k .abort)+WordRAM.Address.span (p.getD (k+1) .abort)
      ≤WordRAM.Address.static p := by
  induction p generalizing k with
  | nil =>simp [List.getD,WordRAM.Address.span,WordRAM.Address.static]
  | cons a p ih =>
    cases k with
    | zero =>
      have z:=WordRAM.Address.static_ok p 0
      simp [List.getD,WordRAM.Address.static] at z ⊢
      exact z
    | succ k =>
      have z:=ih k
      simp [List.getD,WordRAM.Address.static] at z ⊢
      omega

theorem nested (L:Lines b (pc+26) (flag (pc+26)) prog) :
    pc+33≤WordRAM.Address.static (erase prog):=by
  have q:=adjacent (erase prog) (pc+26)
  have l:prog.getD (pc+26) (.ordinary .abort)=.ordinary (.lit (.reg 31) 1):=L.line 0 (show 0<3 by decide)
  have r:prog.getD (pc+26+1) (.ordinary .abort)=.ordinary (.jump (pc+29)):=L.line 1 (show 1<3 by decide)
  rw [erased,erased,l,r] at q
  change 31+1+(pc+29)≤_ at q
  omega

theorem ready (pre:Start (program T front back) u (pack orig X front.length) n)
    (ws:Small b (start T front+33)) (q:Nat) :
    Start (program T front back) u (pack orig X (start T front+33)) (n+q) := by
  have l:Lines b (start T front+26) (flag (start T front+26)) (program T front back):=
    leftPart (line T front back ws)
  exact ⟨⟨(nested l).trans (pre.prog.trans (Nat.le_add_right _ _)),
    fun i=>(pre.moves.2 i).trans (Nat.le_add_right _ _)⟩,pre.prog.trans (Nat.le_add_right _ _),
    pre.rows.trans (Nat.le_add_right _ _),pre.pairs.trans (Nat.le_add_right _ _),pre.columns.trans (Nat.le_add_right _ _)⟩

def stop (T:TensorBlocks.Table) (front:List Code) :=
  let d:=after T (head front).length
  head front ++ FieldCPU.place (project (header T)) (head front).length d ++
  (place d ++ (choose (start T front) (start T front+28) ++ (stash ++ finish (start T front))))

theorem stopEq (T:TensorBlocks.Table) (front back:List Code) :
    program T front back=stop T front++back:=by
  unfold program image launch block link stop
  dsimp only
  rw [List.append_assoc _ _ back,List.append_assoc _ _ back,List.append_assoc _ _ back,List.append_assoc _ _ back]
  rfl

theorem stopLen (T:TensorBlocks.Table) (front:List Code) :
    (stop T front).length=start T front+33:=by
  unfold stop
  dsimp only
  rw [List.length_append,List.length_append,FieldCPU.place,List.length_append,List.length_map,StencilCode.length,
    List.length_append,List.length_append,List.length_append]
  change (head front).length+(StencilCode.size (project (header T))+1)+(83+(23+(3+7)))=_
  unfold start after
  omega
#print axioms ready
#print axioms stopLen
end Large
end Meter
end Roster.Journal
end Salary
end WordRAM.Native.Low32
