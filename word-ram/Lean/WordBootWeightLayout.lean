import WordBootPanel

/-! The input-weight loop and padding code are contiguous pieces of a
fixed instruction list, not hypotheses on an unspecified program. -/
namespace WordBootWeightLayout
open WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordBootCell (embedded)

theorem placed (before after : List Code) (done : Nat) :
    WordBootWeightRun.Placed (before++WordBootWeightRun.code before.length done++after)
      before.length done := by
  let p := before.length
  let L := WordBootWeightRun.code p done
  have point (j : Nat) (hj : j<11) :
      (before++L++after).getD (p+j) (.ordinary .abort) =
        L.getD j (.ordinary .abort) :=
    embedded before L after j (by change j<(WordBootWeightRun.code p done).length; simpa only [show (WordBootWeightRun.code p done).length=11 from rfl] using hj)
  refine ⟨?_,⟨?_,⟨?_⟩,?_,?_⟩,?_,?_⟩
  · exact point 0 (by decide)
  · exact point 1 (by decide)
  · intro j hj
    rw [show p+1+1+j=p+(2+j) by omega,point (2+j) (by omega)]
    have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
    rcases cases with h|h|h|h|h <;> subst j <;> rfl
  · exact point 7 (by decide)
  · exact point 8 (by decide)
  · exact point 9 (by decide)
  · exact point 10 (by decide)

theorem penalty (before after : List Code) :
    (before++WordBootPenalty.code++after).getD before.length (.ordinary .abort) =
      .compute false .old WordBootPenalty.tariff ∧
    (before++WordBootPenalty.code++after).getD (before.length+1) (.ordinary .abort) =
      .execute false WordBootPenalty.fill :=
  ⟨embedded before WordBootPenalty.code after 0 (by decide),
    embedded before WordBootPenalty.code after 1 (by decide)⟩

#print axioms placed
#print axioms penalty
end WordBootWeightLayout
