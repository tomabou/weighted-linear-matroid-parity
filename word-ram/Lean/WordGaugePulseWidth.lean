import WordBootComputedArm
import WordGaugePulsePoly

/- No word side condition depends on the instance beyond n. The coefficient
   includes both real program footprints and any requested static padding. -/
namespace WordBootComputedArm
open WordRAM Native FieldCPU
open WordRAM.FieldCPU.ContactSeed.Invoice (phasePadPoly advanceConst continuationPoly)
open WordRAM.Native.PhaseProgram (water)
open WordBootComputedBudget (back0 extra)
open WordBootSealLink (tail)
open WordBootWarmBudget (coeff)
open RollKernel (Recipe)
set_option maxRecDepth 13000
set_option maxHeartbeats 1300000
variable {k:Nat} (a:Recipe .rect (2*k) (4*k+1)) (ex:Joined.Exits)
  (resume stop:Nat) (back:List Code) (d:Nat)

def coldCoefficient :=
  coeff a.tab (tail a.tab (WordBootRosterAt.slot::back0 a ex resume stop back))+extra a resume stop

def bitCoefficient :=
  ((coldCoefficient a ex resume stop back+1).log2+max 3 (d+1)+2)+
    32*((64+1:Nat).log2+(d+1)+2)+12

theorem bitWidth (n:Nat):
    logUnit n≤bits a ex resume stop back d n ∧
      bits a ex resume stop back d n≤bitCoefficient a ex resume stop back d*logUnit n:=
  WordGlobalWidth.words _ _ d n
    (logWords_width (coldCoefficient a ex resume stop back) (max 3 (d+1)) n).2

def pairedCoefficient (pad:Nat):=
  bitCoefficient a ex resume stop [] d+(bitCoefficient a ex resume stop back d+pad)

theorem pairedWidth (pad n:Nat):
    let b:=bits a ex resume stop [] d n+(bits a ex resume stop back d n+pad)
    logUnit n≤b ∧ b≤pairedCoefficient a ex resume stop back d pad*logUnit n:=by
  obtain ⟨lb,tr⟩:=bitWidth a ex resume stop [] d n
  have full:=(bitWidth a ex resume stop back d n).2
  have extraCost:pad≤pad*logUnit n:=Nat.le_mul_of_pos_right _ (by unfold logUnit;omega)
  unfold pairedCoefficient
  rw [Nat.add_mul,Nat.add_mul]
  exact ⟨lb.trans (Nat.le_add_right _ _),Nat.add_le_add tr (Nat.add_le_add full extraCost)⟩

theorem pairedWater (A size:Nat) {n initial rank debt B₀ i pad:Nat}
    (letters:rank≤n) (init:initial≤B₀*(n+2)^i) (deg:i≤12)
    (sized:phasePadPoly a d A size B₀≤pad):
    let stepRoom:=advanceConst a d A 2 size*(n+2)^5
    Small (bits a ex resume stop [] d n+(bits a ex resume stop back d n+pad))
      (water rank debt initial stepRoom+stepRoom):=
  continuationPoly (cold:=WordBootComputedBudget.bits a ex resume stop back d n)
    a d A size letters init deg sized (Nat.le_add_left _ _)

#print axioms pairedWidth
#print axioms pairedWater
end WordBootComputedArm

