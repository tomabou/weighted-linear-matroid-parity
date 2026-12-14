import PortBitmap
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Sorting by physical index may reorder the unique-matching solver's
queue. The hypotheses for its original-matrix correctness still hold. -/
namespace PortBitmap
open Lean.Grind ParityNonzero PeelArray
variable {F : Type} [Field F] {N : Nat} {A : Nat → Nat → F}
  {R C S T : List Nat} {m : Nat → Nat}

theorem matched (r : S.Perm R) (c : T.Perm C) (h : Pair A R C m) : Pair A S T m := by
  constructor
  · intro i hi
    obtain ⟨v,l⟩ := h.row i (r.mem_iff.mp hi)
    exact ⟨c.mem_iff.mpr v,l⟩
  intro j hj
  obtain ⟨v,l⟩ := h.col j (c.mem_iff.mp hj)
  exact ⟨r.mem_iff.mpr v,l⟩

theorem preserve (r : S.Perm R) (c : T.Perm C) (h : Only A R C m) : Only A S T m :=
  ⟨matched r c h.1,fun _ g i hi => h.2 _ (matched r.symm c.symm g) i (r.mem_iff.mp hi)⟩

theorem unique (nd : (R++C).Nodup) (small : bound N (R++C)) (h : Only A R C m) :
    Only A (order N R) (order N C) m :=
  preserve (pair nd small).1 (pair nd small).2 h

theorem distinct (nd : (R++C).Nodup) (small : bound N (R++C)) :
    (order N R++order N C).Nodup := nd.perm (same nd small).symm

#print axioms unique
#print axioms distinct
end PortBitmap
