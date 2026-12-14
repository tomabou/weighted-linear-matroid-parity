import ForestNumbered

/-! An input-level branch result. The depth function and every
updated tag-owner, live label, price, gate and parent are computed
from the returned ticket itself, not from a proof-level panel. -/
namespace ForestLine.Executable
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ForestLine.Executive ParityExplore ParityGuard
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {e : Ticket F P}

theorem certifiedBooks (h : decideNext u sc = .fold e) :
    Forked u e ∧
    (e.loadBook u).Catalogue sc ∧ (e.afterBook u).Catalogue sc ∧
    (e.afterBook u).Calm (e.again u).M := by
  have w := decision u sc
  rw [h] at w
  let k := Packet.build (mergeEven w.1) w.2.1
  exact ⟨contracted h,k.loadedBook,k.completeBook w.2.2⟩

#print axioms certifiedBooks

end ForestLine.Executable
