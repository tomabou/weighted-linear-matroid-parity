import PortChartCode

/-! Two frame derivations may use different protected prefix lengths.
They concern one and the same unmodified program. Empty suffix makes its
terminal PC an abort, so two such derivations agree off the PC. -/
namespace PortStrips
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
set_option linter.unusedSectionVars false
private theorem sameEnd {S F O : Type} {c : S → Op S F O} {x y z : S} {n m : Nat}
    (a : Segment c x y n) (b : Segment c x z m)
    (hy : c y=.abort) (hz : c z=.abort) : y=z := by
  induction a generalizing z m with
  | stay =>
    cases b with
    | stay => rfl
    | go e _ => rw [hy] at e;contradiction
  | go e _ ih =>
    cases b with
    | stay => rw [hz] at e;contradiction
    | go k g =>
      rw [e] at k
      cases k
      exact ih g hy hz

theorem sameValue {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P]
    [DecidableLE P] {x y z : Ctrl F P} {u : Input F P} {sc : Scalars P}
    {n m : Nat} {t : Cmd}
    (a : Runs sc u t x y n) (b : Runs sc u t x z m) : y.value=z.value := by
  obtain ⟨_,_,qa⟩ := a [] []
  obtain ⟨_,_,qb⟩ := b [] []
  have terminal (w : Ctrl F P) :
      code ([] ++ t.emit ([] : Program).length ++ []) sc u (jump w (([] : Program).length+t.size))=.abort := by
    simp only [List.nil_append,List.append_nil,List.length_nil,Nat.zero_add,code,jump,List.getD]
    rw [List.getElem?_eq_none (Nat.le_of_eq (t.length 0))]
    rfl
  have out := sameEnd qa qb (terminal y) (terminal z)
  have result := congrArg Ctrl.value out
  exact result

#print axioms sameValue
end PortStrips
