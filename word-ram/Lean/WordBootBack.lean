import WordBootArranged

namespace WordBootBack
open WordRAM WordRAM.Native WordRAM.FieldCPU
open WordRAM.FieldCPU.Portal.Loop
open WordRAM.FieldCPU.Joined (Exits)
open RollKernel (Recipe)

set_option maxRecDepth 9000
set_option maxHeartbeats 1300000

theorem append {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits)
    (resume stop : Nat) (back rest : List Code) :
    WordBootArranged.program a o resume stop (back++rest) =
      WordBootArranged.program a o resume stop back++rest := by
  unfold WordBootArranged.program arranged fullProgram stationed WordRAM.FieldCPU.Portal.Loop.program
    executable library
  simp only [List.append_assoc]

theorem replace {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits)
    (resume stop : Nat) (back : List Code) {q : List Code}
    (h : WordBootArranged.program a o resume stop back <+: q) :
    q = WordBootArranged.program a o resume stop (back++q.drop
      (WordBootArranged.program a o resume stop back).length) := by
  let pre := WordBootArranged.program a o resume stop back
  obtain ⟨rest,eq⟩:=h
  change pre++rest=q at eq
  rw [←eq,List.drop_left,append]

#print axioms append
#print axioms replace
end WordBootBack
