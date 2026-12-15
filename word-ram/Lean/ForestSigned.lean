import ForestProposalPivot

/-! Compute the extended signed prices from a charged cut distance,
the recovered matching and old prices. No price extension is selected
from the proof. On every post-pivot axis the values agree with
*every* legal continuation, regardless of how it assigns unused names. -/
namespace ForestLine.Executable.Proposal
open Lean.Grind ParityCode ParityRank ParityProjection ParityBridge ParityBud
  ParityNonzero ParityInstall ParityPeelPass ParityPeelMixed ParityBR
  ParityInvariantNext ForestSquare
variable {F P Q : Type} [Field F] [DecidableEq F]
  [IntModule Q] [LE Q] [LT Q] [DecidableEq Q]
  [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]
  {u : Input F P} {B B' : List Nat}
  (z : ParityCollision.Collision u B B' Q) {m n : Nat → Nat}

variable (d : Proposal F Q)

def copied :=
  let m := d.matching
  let a := d.tags m
  tab (d.rows ++ d.cols) (fun i =>
    match d.newGates.find? (fun p => p.row == i || p.col == i) with
    | none => d.a i
    | some p =>
      let r := a.src p.row
      if p.row = i then d.amount r p.row - d.a r
      else d.amount p.col (m r) - d.a (m r))

def signed := d.prices d.copied

def present (i : Nat) := i ∈ d.beforeRows ++ d.beforeCols ∨
    ∃ p ∈ d.newGates, p.row = i ∨ p.col = i

omit [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem liveAxis {i : Nat} (h : i ∈ (extract z).rows ++ (extract z).cols) :
    (extract z).present i := by
  let d := extract z
  have real : d.B' ++ d.N' ⊆ d.B ++ d.N := z.slots.labels.live.subset
  have old : i ∈ d.B ++ d.N → d.present i := by
    intro hi
    left
    simp only [beforeRows,beforeCols,List.mem_append] at hi ⊢
    grind
  change i ∈ d.rows ++ d.cols at h
  simp only [rows,cols,T,C,List.mem_append,List.mem_map] at h
  rcases h with (b|r|⟨p,m,e⟩)|(n|c|⟨p,m,e⟩)
  · exact old (real (List.mem_append_left _ b))
  · exact .inl (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ r)))
  · exact .inr ⟨p,m,.inl e⟩
  · exact old (real (List.mem_append_right _ n))
  · exact .inl (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ c)))
  exact .inr ⟨p,m,.inr e⟩

variable [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
  {π : ParityUnperturb.Forget Q P} (w : Follow u sc π z)

theorem copyRule :
    let d := extract z
    ∀ p ∈ d.newGates,
      w.h p.row = d.amount ((d.tags d.matching).src p.row) p.row -
        d.a ((d.tags d.matching).src p.row) ∧
      w.h p.col = d.amount p.col (d.matching ((d.tags d.matching).src p.row)) -
        d.a (d.matching ((d.tags d.matching).src p.row)) := by
  intro d p hp
  let r := (d.tags d.matching).src p.row
  have mem : r ∈ d.X := (ready z).fromRow p hp
  have eq : ∀ i ∈ d.X, d.matching i = w.m i :=
    fun _ h => exactMatching z w.matched _ (List.mem_append_left _ h)
  have act : ParityGateH.Rule d.amount w.h (d.tags w.m) w.m p := w.updated.2.1 _ hp
  rw [←d.sameTags eq,ParityGateH.Rule,←eq _ mem] at act
  have y : d.matching r ∈ d.Y := ((matchedOnly z).1.row _ mem).1
  have plan := ParitySenderClose.prepare (ParityCollision.hit z) z.slots
  have ph := ParityAugPrice.on_path z.dual plan
  have left : w.h r = d.a r := w.updated.1 _ (List.mem_append_left _ (ph.1 mem))
  have right : w.h (d.matching r) = d.a (d.matching r) :=
    w.updated.1 _ (List.mem_append_right _ (ph.2 y))
  change w.h p.row = d.amount r p.row - w.h r ∧
      w.h p.col = d.amount p.col (d.matching r) - w.h (d.matching r) at act
  rw [left,right] at act
  exact act

theorem exactCopy (i : Nat) (hi : (extract z).present i) :
    (extract z).copied i = w.h i := by
  let d := extract z
  simp only [copied,tabEq]
  cases e : (extract z).newGates.find? (fun p => p.row == i || p.col == i) with
  | none =>
    have old : i ∈ d.beforeRows ++ d.beforeCols := hi.resolve_right (by
      rintro ⟨p,m,a⟩
      have f := List.find?_eq_none.mp e p m
      rcases a with a|a <;> simp [a] at f)
    exact (w.updated.1 _ old).symm
  | some p =>
    have hit := List.find?_some e
    have price := copyRule z w p (List.mem_of_find?_eq_some e)
    have test : p.row = i ∨ p.col = i := by simpa using hit
    by_cases r : p.row=i
    · subst i; simp only [↓reduceIte]; exact price.1.symm
    have c := test.resolve_left r
    subst i
    simp only [ite_eq_right r]
    exact price.2.symm

theorem exactSigned (i : Nat) (hi : i ∈ (extract z).rows ++ (extract z).cols) :
    (extract z).signed i = ParityInvariantNext.height w i := by
  have eq := exactCopy z w i (liveAxis z hi)
  change (extract z).prices (extract z).copied i = (extract z).prices w.h i
  simp only [prices,ParityDecode.signed,ParityPivotDual.col,eq]

#print axioms liveAxis
#print axioms copyRule
#print axioms exactCopy
#print axioms exactSigned
end ForestLine.Executable.Proposal
