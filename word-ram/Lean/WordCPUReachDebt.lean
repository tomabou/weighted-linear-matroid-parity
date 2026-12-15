import WordCPUPhaseCredit
import WordSourceReach

namespace WordRelative.Source
open Lean.Grind ParityCode PortChart.Exit PortChart.Exit.RoundState.Rotor
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {T : TensorBlocks.Table} {x : Sheet F P}
  {D : PortLedger.Record} {n : Nat}

theorem Paid.debtBudget (p : Paid T sc u x D n) : x.debt u+2≤u.m := by
  induction p with
  | start ok track => exact Nat.le_of_eq ok.2.2.1
  | @move x y _ _ _ _ _ _ _ d ih =>
    have eq : y.debt u=x.debt u := by unfold Sheet.debt;rw [d.basis]
    rw [eq];exact ih
  | @renew _ _ _ c _ _ _ ih =>
    have e : (contactAt c).x.debt u = (after c).debt u+2 := (cycle c).2.2.1
    omega

theorem Reach.debtBudget (r : Reach T sc u x) : x.debt u+2≤u.m := by
  obtain ⟨_,_,p⟩:=r
  exact p.debtBudget

end WordRelative.Source
