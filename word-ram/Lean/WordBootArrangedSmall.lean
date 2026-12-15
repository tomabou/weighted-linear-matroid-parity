import WordBootConcreteArm

namespace WordBootArrangedSmall
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordRAM.FieldCPU.Joined (Exits)
open WordRelative.Source (Full two)
open WordBootFullWarm (pc0)
open WordBootArmed (back0)
open WordBootSealLink (tail)
open WordBootWarmBudget (tailBasis)
open WordBootBasis (attach)
open RollKernel (Recipe)

set_option maxRecDepth 8500
set_option maxHeartbeats 1200000

theorem source_eq {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits)
    (resume stop : Nat) (back : List Code) :
    WordBootArranged.program a o resume stop back = WordBootWithPrices.program a.tab attach (pc0 a.tab)
      (tailBasis a.tab (tail a.tab (WordBootRosterAt.slot::back0 a o resume stop back))) := by
  exact WordBootArranged.install a o resume stop back

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {b f : Nat} {sc : Scalars P} {C : Codec F f}

theorem small {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (o : Exits)
    (resume stop : Nat) (back : List Code) (w : Nat→Int)
    (tiny : Small b (max 12 (WordBootStart.width u)))
    (run2 : u.m=2 → ∃ (W : Nat), u.Legal ∧ (∀ i<u.g,(w i).natAbs≤W) ∧
      WordBootWeightSpec.weightsOK u sc w ∧ Small b (WordBootBasisBudget.oldBound u) ∧
      Small b 479 ∧ Small b (2*(2*(u.g*W)+W+1))) :
    let I := rom b C u w
    let prog := WordBootArranged.program a o resume stop back
    (u.m=0 → Run C I prog (cold C I) (.finish (some [])) 5) ∧
    (u.m%2=1 → Run C I prog (cold C I) (.finish none) (6*(u.m/2)+6)) ∧
    (u.m=2 → ∃ ans q, Run C I prog (cold C I) (.finish ans) q ∧ reveal ans=two sc u ∧
      q≤WordBootLoading.prior u+3) := by
  simp only [source_eq]
  refine ⟨?_,?_,?_⟩
  · intro z
    exact WordBootEntry.empty (C:=C) sc attach _ _ w tiny z
  · intro z
    exact WordBootEntry.odd (C:=C) sc attach _ _ w tiny z
  · intro z
    obtain ⟨W,legal,bounded,correct,space,room,price⟩:=run2 z
    obtain ⟨ans,q,go,ret,bound⟩:=WordBootEntry.rankTwo (C:=C) attach _ _ legal z
      bounded correct space room price
    exact ⟨ans,q,go,ret,by unfold WordBootLoading.prior; omega⟩

#print axioms small
end WordBootArrangedSmall
