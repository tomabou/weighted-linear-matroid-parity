import ForestProposalPivot

/-!
Compute the Schur coefficients on the surviving dummy minor, including
the empty minor. The continuation's witness may be arbitrary away from
the prescribed columns, so only the actual rectangle is compared. -/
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

def dummyRows := d.D ++ d.T
def dummyCols := d.E ++ d.C

def fit :=
  let M := d.table
  gauss d.N' d.dummyRows d.dummyCols M M

theorem dummySquare :
    (extract z).dummyRows.Nodup ∧ (extract z).dummyCols.Nodup ∧
    (extract z).dummyRows.length = (extract z).dummyCols.length := by
  have l := (ParitySenderClose.prepare (ParityCollision.hit z) z.slots).labels
  refine ⟨(List.nodup_append.mp (List.nodup_append.mp l.after).1).2.1,
    (List.nodup_append.mp l.alt).2.1,?_⟩
  have rows := congrArg List.length z.slots.rows
  have cols := congrArg List.length z.slots.cols
  simp only [dummyRows,dummyCols,T,C,List.length_append,List.length_map,extract] at *
  omega

variable [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
  {π : ParityUnperturb.Forget Q P} (w : Follow u sc π z)

theorem exactFit (i : Nat) (hi : i ∈ (extract z).dummyCols)
    (j : Nat) (hj : j ∈ (extract z).N') : (extract z).fit i j = w.fit i j := by
  obtain ⟨nr,nc,eq⟩ := dummySquare z
  have reg : Free (ParityInvariantNext.table w)
      (extract z).dummyRows (extract z).dummyCols := w.represent.pivot
  rw [fit,exactTable z w]
  let A := ParityInvariantNext.table w
  apply solutionUnique reg
    (v:=fun x => gauss (extract z).N' (extract z).dummyRows (extract z).dummyCols A A x j)
    (w:=fun x => w.fit x j) _ i hi
  intro x hx
  exact (solve (extract z).N' nr nc eq reg A j x hx).trans (w.represent.solve _ hx j hj).symm

include w in
theorem explicitRep :
    let d := extract z
    Represents (ParityPad.matrix u) u.rows d.B' d.N' d.dummyRows d.dummyCols d.table d.fit := by
  let d := extract z
  have old : Represents (ParityPad.matrix u) u.rows d.B' d.N' d.dummyRows d.dummyCols
      d.table w.fit := by
    rw [exactTable z w]
    exact w.represent
  have eq (i : Nat) (j : Nat) (hj : j ∈ d.N') :
      mv d.table d.dummyCols (fun r => d.fit r j) i = mv d.table d.dummyCols (fun r => w.fit r j) i :=
    mv_congr _ _ _ (fun r hr => exactFit z w r hr j hj)
  refine ⟨old.pivot,fun i hi j hj => (eq i j hj).trans (old.solve i hi j hj),?_⟩
  intro i hi j hj
  refine Eq.trans ?_ (old.real _ hi _ hj)
  apply mv_congr
  intro x _
  change sch d.table d.fit d.dummyCols x j = sch d.table w.fit d.dummyCols x j
  rw [sch,sch,eq _ _ hj]

#print axioms dummySquare
#print axioms exactFit
#print axioms explicitRep
end ForestLine.Executable.Proposal
