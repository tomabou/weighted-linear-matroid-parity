import ParityBatchBill
import ParityClose
import ParityDefect

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-! The bulk and sequential interpretations of an algebraic advancement. -/
namespace ParityAdvance
open Lean.Grind ParityBR ParityBridge ParityBud ParityPeelPass ParityPeelMixed
  ParityInstall ParityNonzero ParityFixDual ParityInsertAug ParityRank
  ParityAugPrice ParitySelect ParityLayout ParityRound ParityBatch ParityDefect
variable {V K F P R : Type} [Field F] [DecidableEq V] [IntModule P] [LE P] [LT P]
  [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {B N B' N' H D E U W L Z : List V} {M K₀ : V → V → F}
  {A : R → V → F} {rs : List R} {xs ys : List (Gate V)}
  {G : Graph V} {sup : V → V → Prop} {input sol rem : Pairs V}
  (d : ParityTight.Dual G sup K P)
  (old : Basis A rs B) (rep : Represents A rs B N (D++U) (E++W) M K₀)
  (z : Plan d M B N B' N' H D E U W L Z xs ys)

include z in
omit [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem batched (o : Output d A rs M B N B' N' D E U W L Z xs ys)
    (ap : AP1 B (L++Z) input) :
    let J := ys.map Gate.col
    let T := ys.map Gate.row
    defect B input = defect B' input + 2 ∧ Basis A rs B' ∧
    ∃ m, Match G (fun i => i ∈ (L++U)++(Z++W)) m ∧ Only M (L++U) (Z++W) m ∧
      let a := tags (L++U) m ys
      let C := bulk M (ys.map (Job.copy a m))
      Free C ((L++U)++J) ((Z++W)++T) ∧
      ∃ G₁ h, Updated d B N D E U W xs ys a m h ∧
        (∀ S, Product ((B++(D++U))++J) ((B'++(D++T))++W) S C G₁) ∧
        let u := ParityPivotDual.col ((B++(D++U))++J) h
        let post := current B' N' D E T J G₁
        let out := bulk post ((program xs ys).map Job.repair)
        legal post (program xs ys) ∧ Feas out (sep d.S d.q d.cs) u ∧
        (∀ p ∈ xs++ys, Full out p) ∧
        ∃ K₂, Represents A rs B' N' (D++T) (E++J) out K₂ := by
  obtain ⟨basis,m,mat,oo,sch,full,G₁,h,up,prod,chart,subs,now,ok,fin,done,K₂,repr⟩ := o
  refine ⟨decrease z.labels ap,basis,m,mat,oo,?_⟩
  dsimp only
  rw [ParityBatch.install]
  refine ⟨full,G₁,h,up,prod,?_⟩
  try dsimp only
  rw [ParityBatch.restore]
  exact ⟨ok,fin,done,K₂,repr⟩

include old rep in
theorem last {t : K → V × V} {w : V × V → P} {f : ParityPD.Frame V}
    (z₀ : Plan d M B N (ends sol) (ends rem) H D E U W L Z xs ys)
    (f₀ : ParityClose.Final d B D E U xs ys input sol rem w t)
    (r : ParityAugment.Route G f (L++U) (Z++W)) :
    ParityTerminal.Minimum A rs input w sol :=
  ParityClose.minimum d z₀ f₀ (ParityRound.route d z₀ old rep r)

#print axioms batched
#print axioms last
end ParityAdvance
