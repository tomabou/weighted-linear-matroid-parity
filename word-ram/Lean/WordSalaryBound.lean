import WordSalaryWarm
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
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

variable {dir send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)





namespace Opening
open WordBootAuxCPU (atPC)
open WordAudit (blockCount blockWidth)
open Source (Good boot seed)
open WordBootWeightSpec (weightsOK)

variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f}
    {A H : File b} {R W K : Nat} {weights : Nat→Int}


theorem limit (even : u.m%2=0) (pos : 1≤grand u) :
    charge u≤20000*(grand u*grand u*blockWidth (grand u)) := by
  let g:=grand u
  have w : 1≤blockWidth g:=(WordAudit.blockDims pos).1
  have gn : g≤g*g:=Nat.le_mul_of_pos_right _ pos
  have sq : g*g≤g*g*blockWidth g:=Nat.le_mul_of_pos_right _ w
  have eq : (7+521*(g+1))*(2*g+1) = 1042*(g*g)+1577*g+528:=by ring
  change 23+(8+(7+521*(g+1))*(span u+1)+span u*32)+13000*(g*g*blockWidth g)≤
    20000*(g*g*blockWidth g)
  rw [show span u=2*g from (totalColumns u even).symm,eq]
  change 1≤g at pos
  omega

#print axioms limit

end Opening
end Salary
end WordRAM.Native.Low32

