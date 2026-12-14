import ParityInit

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
The ordinary optimum follows from the DF2 inequalities using an
exchange minor against any competing basis of the input columns.
No restriction to parity bases, nor to an enumeration order, occurs here.
-/
namespace ParityInitBest
open Lean.Grind ParityBridge ParityRank ParityBud ParityOptimal
  ParityInit ParityLayout ParityTerminal
variable {V F P : Type} {xs ys : List V}

theorem rearrange [DecidableEq V] (nx : xs.Nodup) (ny : ys.Nodup)
    (eq : ∀ i, i ∈ xs ↔ i ∈ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons i ys => exact False.elim (by simpa using (eq i).mpr List.mem_cons_self)
  | cons x xs ih =>
    obtain ⟨off,nd⟩ := List.nodup_cons.mp nx
    have h := (eq _).mp List.mem_cons_self
    refine List.Perm.trans (List.Perm.cons x (ih nd (ny.erase x) ?_)) (List.perm_cons_erase h).symm
    intro j
    rw [ny.mem_erase_iff,←eq,List.mem_cons]
    grind

variable [Field F] [IntModule P] [LE P] [Std.IsLinearOrder P] [OrderedAdd P]
  {A M : V → V → F} {rs B H X Y : List V} {q : Table V F} {cost : V → P}

theorem inequality (edge : ∀ i j, M i j ≠ 0 → cost i ≤ cost j)
    (nz : minor M X Y ≠ 0) : price cost X ≤ price cost Y := by
  induction X generalizing Y with
  | nil =>
    cases Y with
    | nil => exact Std.le_refl _
    | cons y ys => simp [minor] at nz
  | cons x xs ih =>
    rw [minor] at nz
    obtain ⟨y,rest,p,ne,sub⟩ := expand_term _ _ _ _ nz
    simp only [List.nil_append] at p
    rw [price_perm _ p]
    exact OrderedAdd.add_le_add (edge _ _ ne) (ih sub)

variable [DecidableEq V]

theorem exchange (v : Valid A rs xs cost q) (split : q.B.Perm (H++X)) (sub : Y ⊆ q.N)
    (alt : Basis A rs (H++Y)) : price cost q.B ≤ price cost (H++Y) := by
  have free := exchange_free v.rep H X Y split sub alt
  rw [List.append_nil,List.append_nil] at free
  have dx := (List.nodup_append.mp (split.nodup_iff.mp v.basis.2.1)).2.1
  have dy := (List.nodup_append.mp alt.2.1).2.1
  have n : X.length = Y.length := by
    have same := split.length_eq.symm.trans (v.basis.1.trans alt.1.symm)
    rw [List.length_append,List.length_append] at same
    omega
  have le := inequality v.df2 (free_minor _ _ _ dx dy n free)
  rw [price_perm _ split,price_append,price_append]
  exact OrderedAdd.add_le_add (Std.le_refl _) le

theorem minimum (v : Valid A rs xs cost q) (sub : ys ⊆ xs) (alt : Basis A rs ys) :
    price cost q.B ≤ price cost ys := by
  let test := fun i => decide (i ∈ ys)
  let used := fun i => decide (i ∈ q.B)
  let H := q.B.filter test
  let X := q.B.filter fun i => !(test i)
  let Y := ys.filter fun i => !(used i)
  have split : q.B.Perm (H++X) := filter_split q.B test
  have same : (ys.filter used).Perm H := by
    apply rearrange (alt.2.1.filter _) (v.basis.2.1.filter _)
    simp [used,test,and_comm]
  have p : ys.Perm (H++Y) := (filter_split ys used).trans (same.append_right _)
  have inc : Y ⊆ q.N := by
    intro i hi
    have h : i ∈ ys ∧ i ∉ q.B := by simpa [Y,used] using hi
    exact (List.mem_append.mp (v.part.mem_iff.mp (sub h.1))).resolve_left h.2
  rw [price_perm _ p]
  exact exchange v split inc (basis_perm _ _ alt p)

theorem optimal [DecidableEq F] [DecidableLE P] (hr : rs.Nodup) (hx : xs.Nodup)
    (sub : B ⊆ xs) (h : Basis A rs B) (cost : V → P) :
    ∃ t, greedy A rs xs cost = some t ∧ Valid A rs xs cost t ∧
      ∀ C ⊆ xs, Basis A rs C → price cost t.B ≤ price cost C := by
  obtain ⟨t,e,v⟩ := start hr hx sub h cost
  exact ⟨t,e,v,fun _ s alt => minimum v s alt⟩

#print axioms rearrange
#print axioms inequality
#print axioms exchange
#print axioms minimum
#print axioms optimal
end ParityInitBest
