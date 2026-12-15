import WordFieldCapReturn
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




def snap : List StencilCode.Atom := [.mov 32 3,.mov 33 4,.mov 34 5,.mov 35 6]
def pocket (X:RollCode.Tape F) := StencilCode.after X snap
def head (front:List Code) := front ++ FieldCPU.place (StencilCode.block snap) front.length (front.length+5)
theorem headLen (front:List Code) : (head front).length=front.length+5:=by
  rw [head,List.length_append];rfl

theorem unchangedPocket (i:Nat) (p:i<32 ∨ 35<i) : (pocket X).ix i=X.ix i := by
  have a:i≠32:=by omega
  have z:i≠33:=by omega
  have r:i≠34:=by omega
  have t:i≠35:=by omega
  simp [pocket,snap,StencilCode.after,StencilCode.act,RollCode.setI,ParityMachine.put,a,z,r,t]

theorem saved (i:Nat) (l:3≤i) (r:i≤6) : (pocket X).ix (i+29)=X.ix i:=by
  have hi:i=3∨i=4∨i=5∨i=6:=by omega
  rcases hi with rfl|rfl|rfl|rfl <;>rfl

theorem saveOn (sc:Scalars P) (C:Codec F f₀) (file:File b) (weights:Ix b→Word b)
    (front tail:List Code)
    (pre:Start (head front++tail) u (pack orig X front.length) n)
    (space:Small b (n+4)) :
    ∃j,j≤5 ∧ Start (head front++tail) u (pack orig (pocket X) (head front).length) (n+j) ∧
      Native.Run C ⟨Ordinary.image b C u,weights⟩ (head front++tail)
        (state C file (pack orig X front.length)) (.step (state C file (pack orig (pocket X) (head front).length))) j := by
  have p:StencilCode.Runs (StencilCode.block snap) X (pocket X) 4:=StencilCode.straight X snap
  obtain ⟨j,l,z,r⟩:=FieldCPU.run sc C file weights front tail (front.length+5) p pre space
  rw [headLen]
  have lo:front.length+4≤n+j:=z.moves.1
  exact ⟨_,by omega,⟨⟨by show front.length+5≤n+(j+1);omega,fun i=>
    Nat.le_trans (z.moves.2 i) (by omega)⟩,by exact Nat.le_trans z.prog (by omega),
    by exact Nat.le_trans z.rows (by omega),by exact Nat.le_trans z.pairs (by omega),
    by exact Nat.le_trans z.columns (by omega)⟩,r⟩

def finish (pc:Nat) := flag (pc+26) ++ restore
def start (T:TensorBlocks.Table) (front:List Code) := after T (head front).length+83
def program (T:TensorBlocks.Table) (front back:List Code) :=
  image T (head front) (finish (start T front)++back) (start T front+28)

theorem begins (T:TensorBlocks.Table) (front back:List Code) :
    ∃tail,program T front back=head front++tail:=by
  unfold program image launch block link
  dsimp only
  rw [List.append_assoc (head front)]
  exact ⟨_,rfl⟩

theorem endLine (front back:List Code) (cmd:StencilCode.Cmd) (d alt:Nat)
    (off:front.length+StencilCode.size cmd+1=d)
    (cap:Small b (d+116)) :
    Lines b (d+83+26) (finish (d+83))
      (FieldCPU.link front cmd d (place d++(choose (d+83) alt++(stash++(finish (d+83)++back))))) := by
  have room:Small b (d+((place d++choose (d+83) alt)++stash).length+(finish (d+83)).length):=by
    rw [List.length_append,List.length_append,show (place d).length=83 by rfl,
      show (choose (d+83) alt).length=23 by rfl]
    exact cap
  have l:=tailSite front back ((place d++choose (d+83) alt)++stash) (finish (d+83)) cmd d off room
  rw [List.length_append,List.length_append,show (place d).length=83 by rfl,
    show (choose (d+83) alt).length=23 by rfl,List.append_assoc (place d++choose (d+83) alt),
    List.append_assoc (place d)] at l
  exact l

theorem line (T:TensorBlocks.Table) (front back:List Code)
    (cap:Small b (start T front+33)) :
    Lines b (start T front+26) (finish (start T front)) (program T front back) :=
  endLine (head front) back (project (header T)) (after T (head front).length) (start T front+28) rfl cap
#print axioms saveOn
#print axioms line
end Large
end Meter
end Roster.Journal
end Salary
end WordRAM.Native.Low32
