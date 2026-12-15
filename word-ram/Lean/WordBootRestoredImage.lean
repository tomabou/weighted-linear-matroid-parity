import WordBootWiredImage
import WordGiftOpen

/-! One immutable image including the actual contact entry restores,
trusted terminal test, and both cases of the price relay. -/
namespace WordBootWiredImage
open WordRAM WordRAM.Native WordRAM.FieldCPU
open WordRAM.FieldCPU.Joined (Exits)
open RollKernel (Recipe)

def restored : Tail :=
  ⟨Gift.Restore.visit,fun T f r=>by
    obtain ⟨rest,e⟩ := Gift.Restore.prefixVisit T f r
    exact ⟨rest,e.symm⟩⟩

theorem restored_layout {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits)
    (resume stop done hit : Nat) (init beforeContact back : List Code) :
    code a o resume stop done hit restored init beforeContact back =
      Gift.Restore.exit a.tab (contactStart a o resume stop done hit init beforeContact)++back :=
  Gift.Restore.visitEq _ _ _

#print axioms restored_layout
end WordBootWiredImage
