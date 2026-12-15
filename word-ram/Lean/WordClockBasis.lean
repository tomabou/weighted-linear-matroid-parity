import WordClockInstall
import WordBasisFirst

namespace WordRAM.FieldCPU.Repair.Reseat.Cold
open Lean.Grind Native Native.Low32.Seed PortController WordBootWeightSpec
open ParityCode ParityPrice ParityGuard
open PortChart (Job)
open WordSize Native.Birth
open WordRelative WordRelative.Source
open WordClockMin (role hgt o first)
open PortEvent (pairPrice)
open Low32.Salary.Gather (desc)
open ParityPriceDigits (count)
open WordGram
open StencilPort (header)
set_option maxHeartbeats 2200000
set_option maxRecDepth 6600
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {J:Job F P} {T:TensorBlocks.Table}
  {y:Ctrl F P} {prog:PortChart.Cmd} {weights:Nat→Int} {b s m w K i j:Nat}
  {H:File b} {V:Store} {M:Nat→Int} {lane:Bool} {sg:Int}


def factor (lane:Bool) : Int:=if lane then 2 else 1
def multiple (lane:Bool) (sg:Int) :Int:=if lane then sg else 2*sg
def unitTag (lane:Bool) (sg:Int) (j l:Nat) := multiple lane sg * unit j l
def entry (u:Input F P) (weights:Nat→Int) (lane:Bool) (sg:Int) :=
  if lane then sg * -((WordBootWeightSpec.mass u weights:Int)+1)
  else sg * Launch.launch u weights

def labels (s n j:Nat) (lane:Bool) (sg:Int):Terms Nat:=
  [(s+j,sg),(n-j,multiple lane sg)]

theorem twice (u:Input F P) (weights:Nat→Int) (lane:Bool) (sg:Int) :
    sg*Launch.launch u weights=factor lane*entry u weights lane sg:=by
  cases lane <;> simp only [entry,Launch.launch,factor,Bool.false_eq_true,ite_false,ite_true] <;> ring

theorem rule (supply:Supports M V (grand u) s m w (Launch.ext u weights))
    (min:count u≤j) (max:j<grand u) (signed:sg=1∨sg= -1) (lane:Bool)
    (limit:(Launch.launch u weights).natAbs≤K) :
    Linear.Rule V M m K 2 (labels s (grand u) j lane sg) (factor lane) 1
      (entry u weights lane sg) (decodeAt (grand u) w (unitTag lane sg j)):=by
  have mag: (multiple lane sg).natAbs≤2:=by
    rcases signed with rfl|rfl <;> cases lane <;> decide
  have value:(entry u weights lane sg).natAbs≤K:=by
    unfold Launch.launch at limit
    rcases signed with rfl|rfl <;> cases lane <;> simp [entry,Launch.launch] <;> omega
  refine ⟨?_,?_,?_,value,?_,?_,by decide⟩
  · have:=supply.cover;have:=supply.room
    simp only [labels,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨⟨by omega,by omega⟩,⟨by omega,mag⟩,trivial⟩
  · simp only [labels,WordGram.row,supply.scalar j max,supply.low j max,Launch.ext,
      ite_eq_right (Nat.not_lt_of_ge min),Int.mul_zero,Int.add_zero]
    exact twice _ _ _ _
  · intro c
    simp only [labels,combination,supply.empty j max,supply.one j max,decodeAt]
    cases desc w (grand u) c <;> simp [unitTag]
  · intro c
    unfold decodeAt
    cases desc w (grand u) c <;>simp [unitTag,unit]
    split <;> omega
  cases lane <;> decide

#print axioms rule
end WordRAM.FieldCPU.Repair.Reseat.Cold

