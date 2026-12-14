import BoardFast
/-!
A scan can use compacted physical row and column order. Only the
winning *time* agrees across permutations: simultaneous winners and
the zero prefix need not be returned in the same order.
-/
namespace ForestLine.Executable.Desk
open Lean.Grind ParityPrice ParityCode ParityGuard
variable {F P : Type} (a : Desk F P) (cap : Option (Lex P)) (R C : List Nat)

def ordered : FiveScan.Task Nat Nat (Lex P) F where
  g := {a.s.g with pos := fun i => decide (i ∈ R)}
  xs := R ++ C
  M := a.shelf.M
  cap := cap

variable [Field F] {a cap R C}

theorem supported (cap : Option (Lex P)) (sp : a.shelf.Sparse) (rows : R.Perm a.shelf.rows)
    (cols : C.Perm a.shelf.cols) :
    FiveScan.Support (a.ordered cap R C) := by
  intro i j nz
  obtain ⟨l,r⟩ := sp.2 i j nz
  have no : j ∉ a.shelf.rows := fun h => (List.nodup_append.mp sp.1).2.2 j h j r rfl
  exact ⟨List.mem_append_left _ (rows.mem_iff.mpr l),List.mem_append_right _ (cols.mem_iff.mpr r),
    decide_eq_true (rows.mem_iff.mpr l),decide_eq_false (fun q => no (rows.mem_iff.mp q))⟩

variable [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] [Std.IsLinearOrder P] [OrderedAdd P]

def orderedTime (a : Desk F P) (cap : Option (Lex P)) (R C : List Nat) (sc : Scalars P) :=
  (FiveScanFast.run (a.ordered cap R C)).1.time.map (half sc)

theorem reorder (sp : a.shelf.Sparse) (rows : R.Perm a.shelf.rows) (cols : C.Perm a.shelf.cols) :
    (FiveScan.run (a.ordered cap R C)).time = (FiveScan.run (a.task cap)).time := by
  have l := supported cap sp rows cols
  have r := support a cap sp
  cases x : (FiveScan.run (a.ordered cap R C)).time with
  | none =>
    cases y : (FiveScan.run (a.task cap)).time with
    | none => rfl
    | some t => exact False.elim (FiveScan.impossible _ l x _ (FiveScan.correct _ r y).1)
  | some t =>
    have f := FiveScan.correct _ l x
    obtain ⟨q,y,le⟩ := FiveScan.minimum (a.task cap) r f.1
    have rev : t ≤ q := f.2 _ (FiveScan.correct _ r y).1
    rw [y,Std.le_antisymm le rev]

theorem order_eq {sc : Scalars P} (sp : a.shelf.Sparse) (rows : R.Perm a.shelf.rows)
    (cols : C.Perm a.shelf.cols) : a.orderedTime cap R C sc = a.timed cap sc := by
  rw [orderedTime,timed,fast,(FiveScanFast.agree _).1,(FiveScanFast.agree _).1,
    reorder sp rows cols]

#print axioms supported
#print axioms reorder
#print axioms order_eq
end ForestLine.Executable.Desk
