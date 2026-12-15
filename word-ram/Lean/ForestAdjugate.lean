import ForestSquare
import ParityNonzero

/-! Recover the unique support matching by a single inverse, over any
field, in particular characteristic two. A nonzero inverse entry forces
the complementary minor to be nonsingular. A nonzero original entry
at that position then extends its support matching to the full matrix.
No determinant expansion is used in the executable procedure. -/
namespace ForestSquare
open Lean.Grind ParityNonzero ParityRank ParityBridge ParityConverse

variable {F : Type} [Field F] {A : Mat F} {R C : List Nat}
  {x y : Nat} {v : Nat → F} {m : Nat → Nat}

theorem deletion (nr : R.Nodup) (nc : C.Nodup) (reg : Free A R C)
    (eq : ∀ i ∈ R, mv A C v i = eye i x) (hy : y ∈ C) (nz : v y ≠ 0) :
    Free A (R.erase x) (C.erase y) := by
  intro w hz
  let c := dot A C (zeroAt y w) x
  have rel : ∀ j ∈ C, 1 * zeroAt y w j - c * v j = 0 := by
    apply reg (fun i => 1 * zeroAt y w i - c * v i)
    intro i hi
    rw [dot_sub]
    have h : dot A C v i = eye i x := eq i hi
    rw [h,eye]
    by_cases e : i=x
    · subst i; rw [ite_eq_left rfl]; unfold c; grind
    rw [ite_eq_right e,dot_zeroAt _ _ _ nc,hz _ (nr.mem_erase_iff.mpr ⟨e,hi⟩)]
    grind
  have z : c=0 := by
    have h := rel _ hy
    rw [zeroAt,ite_eq_left rfl] at h
    have := Field.mul_inv_cancel nz
    grind
  intro j hj
  obtain ⟨ne,mem⟩ := nc.mem_erase_iff.mp hj
  have h := rel _ mem
  rw [zeroAt,ite_eq_right ne,z] at h
  grind

theorem force (nd : (R++C).Nodup) (one : Only A R C m)
    (eq : ∀ i ∈ R, mv A C v i = eye i x)
    (hx : x ∈ R) (hy : y ∈ C) (nz : v y ≠ 0) (hit : A x y ≠ 0) : y = m x := by
  obtain ⟨nr,nc,cross⟩ := List.nodup_append.mp nd
  obtain ⟨sq,det⟩ := regular nd one
  have reg := minor_free _ _ _ det
  have small := deletion nr nc reg eq hy nz
  have sz : (R.erase x).length = (C.erase y).length := by
    rw [List.length_erase_of_mem hx,List.length_erase_of_mem hy,sq]
  have det' := free_minor A _ _ (nr.erase x) (nc.erase y) sz small
  have nd' : (R.erase x ++ C.erase y).Nodup :=
    List.nodup_append.mpr ⟨nr.erase x,nc.erase y,
      fun i hi j hj => cross _ (List.mem_of_mem_erase hi) _ (List.mem_of_mem_erase hj)⟩
  obtain ⟨n,sub⟩ := from_minor nd' det'
  have p := List.perm_cons_erase hx
  have whole := grow ((p.append_right _).nodup_iff.mp nd) hy hit sub
  have a : Pair A R C (splice x y n) :=
    ⟨fun _ h => whole.row _ (p.mem_iff.mp h),
      fun _ h => ⟨p.mem_iff.mpr (whole.col _ h).1,(whole.col _ h).2⟩⟩
  simpa [splice] using one.2 _ a _ hx

variable [DecidableEq F]

def pick (A : Mat F) (C : List Nat) (v : Nat → F) (x : Nat) :=
  (C.find? (fun y => decide (A x y ≠ 0 ∧ v y ≠ 0))).getD x

theorem pickEq (nd : (R++C).Nodup) (one : Only A R C m)
    (eq : ∀ i ∈ R, mv A C v i = eye i x) (hx : x ∈ R) : pick A C v x = m x := by
  unfold pick
  cases e : C.find? (fun y => decide (A x y ≠ 0 ∧ v y ≠ 0)) with
  | some y =>
    have z := List.find?_some e
    have pair : A x y ≠ 0 ∧ v y ≠ 0 := of_decide_eq_true z
    exact force nd one eq hx (List.mem_of_find?_eq_some e) pair.2 pair.1
  | none =>
    have h := eq x hx
    have z : mv A C v x = 0 := by
      apply zero_lin
      intro y hy
      have a := List.find?_eq_none.mp e y hy
      simp only [decide_eq_true_eq] at a
      by_cases b : A x y = 0
      · rw [b]; grind
      have c : v y = 0 := Classical.byContradiction (fun k => a ⟨b,k⟩)
      rw [c]; grind
    rw [eye,ite_eq_left rfl,z] at h
    exact (Field.zero_ne_one h).elim

def recover (A : Mat F) (R C : List Nat) :=
  let K := inverse A R C
  let out := tab R (fun i => pick A C (fun j => K j i) i)
  tab (R++C) (fun i =>
    if i ∈ R then out i else (R.find? (fun j => out j == i)).getD i)

theorem recoverEq (nd : (R++C).Nodup) (one : Only A R C m) :
    ∀ i ∈ R++C, recover A R C i = m i := by
  obtain ⟨nr,nc,cross⟩ := List.nodup_append.mp nd
  obtain ⟨sq,det⟩ := regular nd one
  let out := fun i => pick A C (fun j => inverse A R C j i) i
  have row (i : Nat) (hi : i ∈ R) : out i = m i :=
    pickEq nd one (inverseCol nr nc sq (minor_free _ _ _ det) i) hi
  simp only [recover,tabEq]
  intro i hi
  rcases List.mem_append.mp hi with h|h
  · exact (ite_eq_left h).trans (row i h)
  rw [ite_eq_right (fun r => cross _ r _ h rfl)]
  change (R.find? (fun j => out j == i)).getD i = m i
  cases e : R.find? (fun j => out j == i) with
  | none =>
    obtain ⟨hm,inv⟩ := one.1.col _ h
    have a := List.find?_eq_none.mp e _ hm
    simp [row _ hm,inv] at a
  | some j =>
    have hj := List.mem_of_find?_eq_some e
    have test := List.find?_some e
    have eq : out j = i := eq_of_beq test
    rw [row _ hj] at eq
    exact (one.1.row _ hj).2.1.symm.trans (congrArg m eq)

#print axioms deletion
#print axioms force
#print axioms pickEq
#print axioms recoverEq
end ForestSquare
