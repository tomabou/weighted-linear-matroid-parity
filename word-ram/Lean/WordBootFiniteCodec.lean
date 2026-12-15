import WordCPU
import Mathlib.Data.Fintype.EquivFin

/-! Finite-field codes depend on the chosen fixed field only, never on
matrix rank, number of columns, or numerical weights. -/
namespace WordRAM.Ordinary
variable (F : Type) [Fintype F] [Zero F]

def fieldBits : Nat := (Fintype.card F).log2+1

theorem fieldBits_room : Fintype.card F < 2^(fieldBits F) := by
  have pos : 0<Fintype.card F := Fintype.card_pos_iff.mpr ⟨0⟩
  exact (Nat.log2_lt (Nat.ne_of_gt pos)).mp (by unfold fieldBits; omega)

noncomputable def finiteCodec : Codec F (fieldBits F) := by
  let e := Fintype.equivFin F
  let enc (x : F) : Ix (fieldBits F) :=
    ⟨(e x).val,Nat.lt_trans (e x).isLt (fieldBits_room F)⟩
  let dec (i : Ix (fieldBits F)) : F :=
    if h : i.val<Fintype.card F then e.symm ⟨i.val,h⟩ else 0
  refine ⟨enc,dec,?_⟩
  intro x
  change (if h : (e x).val<Fintype.card F then e.symm ⟨(e x).val,h⟩ else 0)=x
  rw [dite_eq_left (e x).isLt]
  exact e.symm_apply_apply x

#print axioms finiteCodec
end WordRAM.Ordinary
