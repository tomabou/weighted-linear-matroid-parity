import WordBootCertified
import WordAuditDocked

/-! Static linking of the cold prefix and the physical alias-aware field
portal. Every input uses the same instruction list for this recipe. The
unverified remaining phase continuations are not inserted by an oracle:
they have to be fixed code at the explicit continuation ports. -/
namespace WordPhaseProgram
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordRAM.FieldCPU.Gauss (suffix)
open WordRAM.FieldCPU.Portal.Loop (readyProgram preface)
open WordRAM.FieldCPU.Joined (Exits)
open WordBootWithPrices (program frontWith)
open WordBootBasis (attach)
open RollKernel (Recipe)
open TensorBlocks (Table)

set_option maxRecDepth 8500
set_option maxHeartbeats 1600000

def entry (T : Table) (stage : Nat→List Code) : Nat := (program T stage 0 []).length
def front (T : Table) (stage : Nat→List Code) : List Code := program T stage (entry T stage) []

theorem front_length (T : Table) (stage : Nat→List Code) : (front T stage).length=entry T stage := by
  unfold front entry program WordRAM.FieldCPU.Gauss.program
  simp only [WordRAM.FieldCPU.Gauss.linkCore,WordRAM.FieldCPU.place,
    List.length_append,List.length_cons,List.length_nil,Nat.add_zero]

def code {k : Nat} (T : Table) (a : Recipe .rect (2*k) (4*k+1)) (stage : Nat→List Code)
    (o : Exits) (exit : Nat) (back : List Code) : List Code :=
  readyProgram a (front T stage) o exit back

theorem front_prefix {k : Nat} (T : Table) (a : Recipe .rect (2*k) (4*k+1)) (stage : Nat→List Code)
    (o : Exits) (exit : Nat) (back : List Code) : front T stage <+: code T a stage o exit back := by
  open WordRAM.FieldCPU.Portal.Loop WordRAM.FieldCPU.Joined in
  unfold code readyProgram fullProgram stationed WordRAM.FieldCPU.Portal.Loop.program
    WordRAM.FieldCPU.executable WordRAM.FieldCPU.library WordRAM.FieldCPU.Portal.Loop.anchor preface
  simp only [List.append_assoc]
  exact List.prefix_append _ _

theorem append_code (T : Table) (stage : Nat→List Code) (ret : Nat) (tail : List Code) :
    program T stage ret tail = program T stage ret [] ++ tail := by
  unfold program WordRAM.FieldCPU.Gauss.program WordRAM.FieldCPU.Gauss.linkCore
  simp only [List.append_assoc,List.cons_append,List.append_nil]

def after {k : Nat} (T : Table) (a : Recipe .rect (2*k) (4*k+1)) (stage : Nat→List Code)
    (o : Exits) (exit : Nat) (back : List Code) :=
  (code T a stage o exit back).drop (entry T stage)

theorem linked {k : Nat} (T : Table) (a : Recipe .rect (2*k) (4*k+1)) (stage : Nat→List Code)
    (o : Exits) (exit : Nat) (back : List Code) :
    code T a stage o exit back=program T stage (entry T stage) (after T a stage o exit back) := by
  obtain ⟨r,e⟩ := front_prefix T a stage o exit back
  have drop : after T a stage o exit back=r := by
    unfold after
    rw [←e,←front_length T stage,List.drop_left]
  rw [←e,drop,append_code]
  rfl

#print axioms linked
end WordPhaseProgram
