import PeelSolve
import PeelMachine
import StencilPivotFetch
import PortPivotPaid
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Absolute PC footprint of the peel-and-publish prefix, independent
of input values and dimensions. Its return address is precisely the
entry point of the already verified ambient-pivot loop. -/
namespace PeelSeal
open StencilCode
open TensorBlocks (Table)

def save : List Atom := [.save 10 28,.inc 10,.save 10 29]
def cmd (t : Table) := StencilPivotFetch.locate t ;;ₜ block save
def fee (N : Nat) := 13*N+30
end PeelSeal

namespace PortPeelLead
open ParityCode (Program)
open PortStencilNext (addr)
open TensorBlocks (Table)

def size (t : Table) := PeelMachine.size t PeelSolve.cmd + StencilCode.size (PeelSeal.cmd t)
def code (t : Table) (pc : Nat) :=
  PeelMachine.emit t PeelSolve.cmd pc ++
    StencilCode.emit (PeelSeal.cmd t) (pc+PeelMachine.size t PeelSolve.cmd)
def front (t : Table) (p : Program) := p ++ code t (addr p)
def fee (t : Table) (N w L : Nat) := 200*(L+1)^2 * PeelProbe.fee t w + 13*N+30

theorem length (t : Table) (pc : Nat) : (code t pc).length=size t := by
  rw [code,List.length_append,PeelMachine.length,StencilCode.length];rfl
theorem pc (t : Table) (p : Program) : addr (front t p)=addr p+size t := by
  rw [front,addr,addr,List.length_append,length,Nat.add_assoc]

#print axioms length
#print axioms pc
end PortPeelLead
