import ForestMatching

/-!
Proposal block pivot and normalized coefficient table on a computed board.
Only the universal product equations of a continuation are used
to identify the pivot. These equations force a right inverse on
each source unit vector; squareness then forces uniqueness.
-/
namespace ForestSquare
open Lean.Grind ParityInsertAug ParityRank ParityBridge ParityProjection
variable {F : Type} [Field F] {A G : Mat F} {R C : List Nat}

theorem productFree (nr : R.Nodup) (nc : C.Nodup) (eq : R.length = C.length)
    (p : Product R C R A G) : Free (column R A) R C := by
  have left : Free (turn (column R A)) C R := by
    intro v hv i hi
    have z : ∀ j ∈ C, val (column R A) R v j = 0 := by
      intro j hj
      refine Eq.trans ?_ (hv j hj)
      apply congr_lin
      intro k _
      rw [turn]
      grind
    rw [←coord v A hi nr,relation p v hi]
    apply zero_lin
    intro j hj
    rw [z j hj]
    grind
  exact transpose_free nc nr eq.symm left

variable [DecidableEq F]

theorem computedProduct (nr : R.Nodup) (nc : C.Nodup) (eq : R.length = C.length)
    (p : ∀ S, Product R C S A G) (cols : List Nat) (i : Nat) (hi : i ∈ C) (j : Nat) :
    gauss cols R C (column R A) (column R A) i j = G i j := by
  have reg := productFree nr nc eq (p R)
  have sol := solve cols nr nc eq reg (column R A) j
  apply solutionUnique reg (v:=fun x => gauss cols R C (column R A) (column R A) x j)
    (w:=fun x => G x j) _ i hi
  intro x hx
  rw [sol x hx]
  exact p [j] x hx j List.mem_cons_self

#print axioms productFree
#print axioms computedProduct
end ForestSquare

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

def pivot :=
  let A := ParityInsertAug.column d.src (d.installed d.matching)
  gauss d.cols d.src d.target A A

def runCached (R C : List Nat) (M : Mat F) : List (Gate Nat) → Mat F
  | [] => M
  | p::ps => runCached R C (cache R C (fix M p)) ps

def table :=
  runCached d.rows d.cols (pad d.rows d.cols d.pivot) (program d.oldGates d.newGates)

omit [DecidableEq F] in
theorem runEq (R C : List Nat) (M : Mat F) (ps : List (Gate Nat)) :
    runCached R C M ps = ParityPeelPass.run M ps := by
  induction ps generalizing M with
  | nil => rfl
  | cons p ps ih =>
    rw [runCached,cacheEq,ParityPeelPass.run,ih]

theorem square :
    (extract z).src.Nodup ∧ (extract z).target.Nodup ∧
      (extract z).src.length = (extract z).target.length := by
  have l := (ParitySenderClose.prepare (ParityCollision.hit z) z.slots).labels
  have eq := (ParityNonzero.regular (ParityAugment.basic l) (matchedOnly z)).1
  refine ⟨l.before,l.after,?_⟩
  have a := l.old.length_eq
  have b := l.new.length_eq
  simp only [List.length_append] at a b eq
  simp only [src,beforeRows,C,target,rows,T,List.length_append,List.length_map]
  simp only [extract]; omega

variable [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
  {π : ParityUnperturb.Forget Q P} (w : Follow u sc π z)

theorem exactPivot : ∀ i ∈ (extract z).target, ∀ j, (extract z).pivot i j = w.inverse i j := by
  obtain ⟨nr,nc,eq⟩ := square z
  have h : ∀ S, ParityInsertAug.Product (extract z).src (extract z).target S
      ((extract z).installed (extract z).matching) w.inverse := by
    rw [exactInstallation z w.matched]
    exact w.pivot
  exact computedProduct nr nc eq h (extract z).cols

theorem exactTable : (extract z).table = ParityInvariantNext.table w := by
  let d := extract z
  have eq : pad d.rows d.cols d.pivot = pad d.rows d.cols w.inverse := by
    funext i j
    rw [pad,pad]
    split
    next e => exact exactPivot z w i (List.mem_append_left _ e.1) j
    rfl
  rw [table,runEq,eq]
  rfl
#print axioms runEq
#print axioms square
#print axioms exactPivot
#print axioms exactTable
end ForestLine.Executable.Proposal
