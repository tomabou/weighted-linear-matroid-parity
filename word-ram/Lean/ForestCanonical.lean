import ForestSigned
import ForestFit

/-! The canonical installed table and the computed prices satisfy
the original (unrelaxed) price-update and full product obligations. -/
namespace ForestLine.Executable.Proposal
open Lean.Grind ParityCode ParityRank ParityProjection ParityBridge ParityBud
  ParityNonzero ParityInstall ParityPeelPass ParityPeelMixed ParityBR
  ParityInvariantNext ForestSquare
variable {F P Q : Type} [Field F] [DecidableEq F]
  [IntModule Q] [LE Q] [LT Q] [DecidableEq Q]
  [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]
  {u : Input F P} {B B' : List Nat}
  (z : ParityCollision.Collision u B B' Q) {m n : Nat → Nat}

open ParityInvariantPrice ParityConnectWitness
variable [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
  {π : ParityUnperturb.Forget Q P} (w : Follow u sc π z)

theorem exactUnsigned (i : Nat) (hi : i ∈ (extract z).rows ++ (extract z).cols) :
    unsigned z (extract z).copied i = unsigned z w.h i := by
  simp only [unsigned,ParityPivotDual.col,exactCopy z w _ (liveAxis z hi)]

include w in
theorem updated : Updated z (extract z).matching (extract z).copied := by
  let d := extract z
  have existing : ∀ i ∈ d.beforeRows++d.beforeCols, d.copied i = d.a i :=
    fun _ h => (exactCopy z w _ (.inl h)).trans (w.updated.1 _ h)
  refine ⟨existing,?_,?_⟩
  · intro p hp
    let r := (d.tags d.matching).src p.row
    have mem : r ∈ d.X := (ready z).fromRow _ hp
    have old := ParityAugPrice.on_path z.dual (ParitySenderClose.prepare (ParityCollision.hit z) z.slots)
    have src : d.copied r = d.a r := existing _ (List.mem_append_left _ (old.1 mem))
    have target : d.copied (d.matching r) = d.a (d.matching r) :=
      existing _ (List.mem_append_right _ (old.2 ((matchedOnly z).1.row _ mem).1))
    have er : d.copied p.row = w.h p.row :=
      exactCopy z w _ (.inr ⟨p,hp,.inl rfl⟩)
    have ec : d.copied p.col = w.h p.col :=
      exactCopy z w _ (.inr ⟨p,hp,.inr rfl⟩)
    change d.copied p.row = d.amount r p.row - d.copied r ∧
      d.copied p.col = d.amount p.col (d.matching r) - d.copied (d.matching r)
    rw [src,target,er,ec]
    exact copyRule z w _ hp
  intro _ p hp
  have mem := ParityInvariantPost.positioned z hp
  change d.amount p.row p.col = -unsigned z d.copied p.row + unsigned z d.copied p.col
  rw [exactUnsigned z w _ (List.mem_append_left _ mem.1),
    exactUnsigned z w _ (List.mem_append_right _ mem.2)]
  exact w.updated.2.2 p hp

include w in
theorem computed :
    let d := extract z
    ∀ S, ParityInsertAug.Product d.src d.target S (d.installed d.matching) d.pivot := by
  intro d S i hi j hj
  have sol : ParityInsertAug.Product d.src d.target S (d.installed d.matching) w.inverse := by
    rw [exactInstallation z w.matched]
    exact w.pivot S
  refine (sol _ hi _ hj).trans ?_
  apply congr_lin
  intro k hk
  rw [exactPivot z w k hk j]

omit [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] [IntModule P] [LE P] [DecidableLE P] in
theorem canonicalTable :
    (extract z).table = ParityInvariantPost.output z (extract z).pivot := by
  rw [table,runEq]
  rfl

theorem sameTable :
    ParityInvariantPost.output z (extract z).pivot = ParityInvariantPost.output z w.inverse :=
  (canonicalTable z).symm.trans (exactTable z w)

include w in
theorem explicitLedger :
    Ledger u sc π B' z.N' (ParityInvariantPost.output z (extract z).pivot)
      (post z (extract z).copied) := by
  rw [sameTable z w]
  apply Ledger.display w.ledger (.refl _) (.refl _)
  intro i hi
  apply exactSigned z w
  exact List.mem_append.mpr ((List.mem_append.mp hi).imp
    (fun h => List.mem_append_left _ h) (fun h => List.mem_append_left _ h))

include w in
theorem explicitWaiting : ∀ J I A R C V W H X Y,
    Request z.dual B' z.N' z.R z.Z (z.old.map z.gate) (replacements z) J I A R C V W H X Y →
    GoodWitness (ParityInvariantPost.output z (extract z).pivot) z.dual.S z.dual.q z.dual.cs
      (unsigned z (extract z).copied) X Y := by
  intro J I A R C V W H X Y r
  rw [sameTable z w]
  obtain ⟨reg,eq⟩ := w.waiting _ _ _ _ _ _ _ _ _ _ r
  refine ⟨reg,?_⟩
  have er : X.map (fun i => - unsigned z (extract z).copied i) =
      X.map (fun i => - unsigned z w.h i) := by
    apply List.map_congr_left
    exact fun i hi => congrArg Neg.neg
      (exactUnsigned z w _ (List.mem_append_left _ (r.postRows hi)))
  have ec : Y.map (unsigned z (extract z).copied) = Y.map (unsigned z w.h) :=
    List.map_congr_left (fun i hi => exactUnsigned z w i (List.mem_append_right _ (r.postCols hi)))
  unfold price
  rw [er,ec]
  exact eq

#print axioms exactUnsigned
#print axioms updated
#print axioms computed
#print axioms canonicalTable
#print axioms sameTable
#print axioms explicitLedger
#print axioms explicitWaiting
end ForestLine.Executable.Proposal
