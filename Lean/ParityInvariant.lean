import ParityInvariantCuts
import ParityInvariantPort

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-! The final edge branch never assumes Last or Guard. A terminal exchange
can be reindexed on the same labels. Only the nonterminal branch needs to
carry witnesses into the next iteration. -/
namespace ParityInvariant
open Lean.Grind ParityCode ParityBridge ParityBud ParityPad ParityUnperturb
  ParityCollision ParityDefect ParityInvariantPrice ParityInvariantCuts
  ParityInvariantPort ParityLoop

variable {F P Q : Type} [Field F] [DecidableEq F]
  [IntModule Q] [LE Q] [LT Q] [DecidableEq Q]
  [IntModule P] [LE P] [DecidableLE P] {u : Input F P}
  {sc : Scalars P} {π : Forget Q P} {B B' : List Nat}
  {z : Collision u B B' Q}

structure Trace (u : Input F P) (sc : Scalars P) (π : Forget Q P) (z : Collision u B B' Q) : Prop where
  ledger : Ledger u sc π B z.N z.M z.dual.h
  cuts : Shape z
  charts : ∀ k ∈ z.old, Nonempty (Chart z k)

theorem guarded (h : Trace u sc π z) : Guarded z :=
  guardAll z h.charts

variable [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]

omit [OrderedAdd Q] in
theorem close (h : Trace u sc π z) (done : defect B' (lines u) = 0) :
    Last u sc π (clean z h.cuts (cover z h.cuts done)) := by
  obtain ⟨part,eq⟩ := summary h.ledger
  refine ⟨part,rfl,?_,?_⟩
  · intro k hk e he
    exact whole (h.cuts.cut _ (ParityInvariantCuts.stored z hk)) he
  · intro e he
    change π.map (ParityPivotDual.col (B++(z.D++z.U)) z.dual.h e.1 +
      ParityPivotDual.col (B++(z.D++z.U)) z.dual.h e.2) = _
    rw [untouched z _ (ParityTight.ends_iff.mpr ⟨e,he,.inl rfl⟩),
      untouched z _ (ParityTight.ends_iff.mpr ⟨e,he,.inr rfl⟩)]
    exact eq e he

theorem last (h : Trace u sc π z) (base : Basis (matrix u) u.rows B)
    (two : defect B (lines u) = 2) :
    ∃ z' : Collision u B B' Q, Last u sc π z' := by
  have dec := (update z base).2.2
  exact ⟨_,close h (by omega)⟩

theorem advance (h : Trace u sc π z) (base : Basis (matrix u) u.rows B)
    {r : Prop} (back : After z → Carried z → 0 < defect B' (lines u) → r) :
    ∃ z' : Collision u B B' Q, (defect B (lines u) = 2 → Last u sc π z') ∧
      (After z' → (Guarded z' → Carried z') → 0 < defect B' (lines u) → r) := by
  by_cases two : defect B (lines u) = 2
  · obtain ⟨z',ready⟩ := last h base two
    refine ⟨z',fun _ => ready,?_⟩
    intro _ _ pos
    have := (update z base).2.2
    omega
  exact ⟨z,fun e => (two e).elim,fun after keep => back after (keep (guarded h))⟩

#print axioms guarded
#print axioms close
#print axioms last
#print axioms advance
end ParityInvariant
