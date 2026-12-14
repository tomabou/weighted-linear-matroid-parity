import PortRecordRoles
import PortRecordStocks

/-! Two bounded scratch intervals cover *all* high writes. In
particular a following dispatch can still read the roster and the
fresh-pair queue as well as the store directory above the banks. -/
namespace PortRecordStart
open ParityCode PortChart
open TensorBlocks (Table)
open PortRoster (Roster)
variable {F P : Type} {t : Table} {u : Input F P} {x y z w : Ctrl F P}
  {R : Nat} {r : Roster} {g : Nat → Nat}

structure PreFrame (t : Table) (u : Input F P) (x y : Ctrl F P) : Prop where
  keep : ∀ i, (i<10 ∨ (21<i ∧ i<27) ∨ 37<i) →
    i<output t u ∨ roles t u+4*u.n≤i → y.index i=x.index i
  vals : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result

structure Exterior (t : Table) (u : Input F P) (R : Nat) (x y : Ctrl F P) : Prop where
  keep : ∀ i, (i<10 ∨ (21<i ∧ i<27) ∨ (37<i ∧ i<58) ∨ 100≤i) →
    (i<output t u ∨ roles t u+4*u.n≤i) →
    (i<R ∨ R+24*(64*u.n)≤i) → y.index i=x.index i
  vals : ∀ i, i<R ∨ R+24*(64*u.n)≤i → y.value i=x.value i
  field : y.field=x.field
  res : y.result=x.result

theorem prepareFrame (a : Quota t u x y)
    (b : PortClass.Frame y z (roles t u) (roles t u+4*u.n))
    (c : PortClass.Done z w (4*u.n) (output t u) r g) : PreFrame t u x w := by
  have hi : output t u+4*(4*u.n)≤roles t u := by unfold output roles;omega
  refine ⟨?_,c.val.trans (b.val.trans a.val),c.field.trans (b.field.trans a.field),
    c.res.trans (b.res.trans a.res)⟩
  intro i lo m
  exact (c.keep _ (by omega) (by omega)).trans
    ((b.keep _ (by omega) (by omega)).trans (a.keep _ lo))

theorem PreFrame.combine (a : PreFrame t u x y)
    (b : PortRecordBank.Frame R (R+24*(64*u.n)) y z) : Exterior t u R x z := by
  refine ⟨?_,?_,b.field.trans a.field,b.result.trans a.res⟩
  · intro i lo mid hi
    apply Eq.trans _ (a.keep i (by omega) mid)
    rcases hi with low|high
    · exact b.keep i (by omega)
    exact b.high i high
  intro i hi
  apply Eq.trans _ (congrFun a.vals i)
  exact hi.elim (b.vals i) (b.values i)

#print axioms prepareFrame
#print axioms PreFrame.combine

end PortRecordStart
