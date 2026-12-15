import ForestCanonical

/-!
Canonical exact implementation of the old continuation interface.
The old witness appears only in proofs; the matching, block pivot,
signed extension and dummy fit fields are projected from the arrays.
No field of the canonical result depends on the witness chosen.
-/
namespace ForestLine.Executable.Proposal
open Lean.Grind ParityCode ParityRank ParityProjection ParityBridge ParityBud
  ParityNonzero ParityInstall ParityPeelPass ParityPeelMixed ParityBR
  ParityInvariantNext ForestSquare
variable {F P Q : Type} [Field F] [DecidableEq F]
  [IntModule Q] [LE Q] [LT Q] [DecidableEq Q]
  [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]
  {u : Input F P} {B B' : List Nat}
  (z : ParityCollision.Collision u B B' Q) {m n : Nat → Nat}

open ParityInvariantPrice ParityInvariantPost
variable [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
  {π : ParityUnperturb.Forget Q P}

def canonical (w : Follow u sc π z) : Follow u sc π z where
  m := (extract z).matching
  inverse := (extract z).pivot
  h := (extract z).copied
  fit := (extract z).fit
  basis := w.basis
  matched := realized z
  updated := updated z w
  pivot := computed z w
  represent := by
    rw [←canonicalTable z]
    exact explicitRep z w
  normalized := by rw [sameTable z w]; exact w.normalized
  support := by rw [sameTable z w]; exact w.support
  ledger := explicitLedger z w
  df1 := (summary (explicitLedger z w)).2
  df2 := by
    rw [sameTable z w]
    intro i j nz
    obtain ⟨a,b⟩ := w.support i j nz
    change _ ≤ (extract z).signed i + (extract z).signed j
    rw [exactSigned z w i (List.mem_append_left _ a),
        exactSigned z w j (List.mem_append_right _ b)]
    exact w.df2 _ _ nz
  df3 := by
    intro k m
    have ⟨a,b⟩ := positioned z (indexed z m).1
    change (extract z).signed _ + (extract z).signed _ = _
    rw [exactSigned z w _ (List.mem_append_left _ a),exactSigned z w _ (List.mem_append_right _ b)]
    exact w.df3 _ m
  protectedEq := by rw [sameTable z w]; exact w.protectedEq
  waiting := explicitWaiting z w

def deterministic (w : ParityInvariantCarry.Follow u sc π z) :
    ParityInvariantCarry.Follow u sc π z :=
  ParityInvariantCarry.strengthen (canonical z w.toFollow)

theorem independent (v w : ParityInvariantCarry.Follow u sc π z) :
    deterministic z v = deterministic z w := rfl

theorem determinism (w : ParityInvariantCarry.Follow u sc π z) :
    let d := extract z
    let f := deterministic z w
    f.m = d.matching ∧ f.h = d.copied ∧ f.inverse = d.pivot ∧ f.fit = d.fit ∧
    ParityInvariantNext.table f.toFollow = d.table ∧
    ParityInvariantNext.height f.toFollow = d.signed :=
  ⟨rfl,rfl,rfl,rfl,(canonicalTable z).symm,rfl⟩


#print axioms independent
#print axioms determinism

end ForestLine.Executable.Proposal
