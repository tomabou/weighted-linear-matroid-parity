import WordPhaseProgram
import WordBootLoading
import WordSalaryWarm
import WordBootBasisBudget

namespace WordBootFullWarm
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordBootWithPrices (program frontWith)
open WordBootBasis (attach)
open WordBootBasisBudget (cap oldBound)
open WordPhaseProgram (entry front)
open WordBootAuxCPU (atPC)
open WordRAM.FieldCPU (state)
open WordRAM.FieldCPU.Gauss (Result)
open WordRAM.Native.Low32.Salary.Opening (warm free dirAt)
open WordRelative.Source (Good seed boot)
open RollCode (pack Tape)
open PortController (grand span)
open WordAudit (blockWidth)
open TensorBlocks (Table)
open WordRAM.Native.Birth (First)

set_option maxRecDepth 8500
set_option maxHeartbeats 2000000

def pc0 (T : Table) := WordPhaseProgram.entry T attach
def pc1 (T : Table) := pc0 T+55

def code (T : Table) (tail : List Code) :=
  program T attach (pc0 T) (warm (pc0 T)++tail)

theorem link (T : Table) (tail : List Code) :
    code T tail=front T attach++warm (pc0 T)++tail := by
  exact (WordPhaseProgram.append_code T attach (pc0 T) (warm (pc0 T)++tail)).trans
    (List.append_assoc (front T attach) (warm (pc0 T)) tail).symm

theorem code_length (T : Table) : (code T []).length=pc1 T := by
  simp only [link,List.append_nil,List.length_append,WordPhaseProgram.front_length,
    WordRAM.Native.Low32.Salary.Opening.warm_length,pc1,pc0]


#print axioms code_length
end WordBootFullWarm
