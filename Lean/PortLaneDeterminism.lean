import PortLaneSafeStep
import PortLaneProbe

/-! Any two certified outcomes of the same compiled controller are
the same concrete state, ignoring only the caller's initial PC.
In particular read-footprint and whole-tape frame proofs can be
combined even when they were obtained by different correctness proofs. -/
namespace PortLaneDeterminism
open Lean.Grind PortChart ParityCode ParityMachine ParityRectRun
set_option linter.unusedSectionVars false

theorem terminal {S F O : Type} {c : S → Op S F O} {x y z : S} {n m : Nat}
    (a : Segment c x y n) (b : Segment c x z m)
    (ya : ∀ q, c y ≠ .step q) (za : ∀ q, c z ≠ .step q) : y=z := by
  induction a generalizing m z with
  | stay =>
    cases b with
    | stay => rfl
    | go edge _ => exact False.elim (ya _ edge)
  | go e rest ih =>
    revert za
    cases b with
    | stay =>
      intro za
      exact False.elim (za _ e)
    | go f tail =>
      intro za
      have same := Op.step.inj (e.symm.trans f)
      rw [←same] at tail
      exact ih tail ya za

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {c : Cmd}

theorem done (a : Runs sc u c x y n) (b : Runs sc u c x z m) :
    jump y c.size=jump z c.size := by
  obtain ⟨_,_,ra⟩ := a [] []
  obtain ⟨_,_,rb⟩ := b [] []
  simp only [List.length_nil,List.nil_append,List.append_nil,Nat.zero_add] at ra rb
  have stop (q p : Ctrl F P) : code (c.emit 0) sc u (jump q c.size)≠.step p := by
    unfold code jump
    have far : (c.emit 0).length≤c.size := by simp [c.length]
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by exact far)]
    simp [decode]
  exact terminal ra rb (stop _) (stop _)

#print axioms done
end PortLaneDeterminism
