import ParityRank
import ParityLayout

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
# Global optimality on the original input, from a single terminal certificate

An arbitrary rectangular matrix is given by its entries on named rows and
the endpoints of a list of disjoint pairs. The list E of cuts, dummy incidence,
prices and extended matrix are *independent of the competitor*. The certificate
does not store or assume an exchange determinant or matching for any alternative.
A certificate need not include a search history, BT2, or even laminarity.
-/
namespace ParityTerminal
open Lean.Grind ParityBud ParityRank ParityOptimal ParityBridge ParityLayout
variable {R V F P J : Type} [Field F]

theorem basis_perm (A : R → V → F) (rs : List R) {xs ys : List V}
    (h : Basis A rs xs) (p : xs.Perm ys) : Basis A rs ys := by
  refine ⟨p.length_eq.symm.trans h.1, p.nodup_iff.mp h.2.1, ?_⟩
  intro b hz y hy
  apply h.2.2 b _ y (p.mem_iff.mpr hy)
  intro i hi
  exact (lin_perm (fun x => A i x * b x) p).trans (hz i hi)

variable [IntModule P] [LE P]

/-- G is the ordered input pair list, B the proposed answer. N lists the
remaining pairs. M has its entries extended by zero off the row/column panel.
The first endpoint of t j is the row-side vertex of dummy pair j. -/
structure Cert (A : R → V → F) (rs : List R) (G : Pairs V)
    (w : V × V → P) (B : Pairs V) (J : Type) where
  N : Pairs V
  cs : List J
  t : J → V × V
  M : V → V → F
  K : V → V → F
  part : G.Perm (B++N)
  distinct : (ends B ++ ends N ++ ends (cs.map t)).Nodup
  feasible : Basis A rs (ends B)
  repr : Represents A rs (ends B) (ends N) (dr (cs.map t)) (dc (cs.map t)) M K
  a : V → P
  q : J → P
  s : J → V → Bool
  hn : cs.Nodup
  realCut : ∀ j ∈ cs, ∀ e ∈ B++N, s j e.1 = s j e.2
  dummyCut : ∀ j ∈ cs, ∀ k ∈ cs, (s j (t k).1 ≠ s j (t k).2 ↔ j = k)
  nonneg : ∀ j ∈ cs, 0 ≤ q j
  df1in : ∀ e ∈ B, a e.1 + a e.2 = -(w e)
  df1out : ∀ e ∈ N, a e.1 + a e.2 = w e
  df2 : ∀ x y, M x y ≠ 0 → sep s q cs x y ≤ a x + a y
  df3 : ∀ j ∈ cs, a (t j).1 + a (t j).2 = q j

variable {A : R → V → F} {rs : List R} {G B : Pairs V} {w : V × V → P}
variable [DecidableEq V]

/-- All square exchange minors, derived from a representation, disjoint
    pairs and the original column kernel of an arbitrary competing basis. -/
theorem exchange_minor (z : Cert A rs G w B J) (H X Y : Pairs V)
    (hp : B.Perm (H++X)) (hy : Y.Sublist z.N)
    (alt : Basis A rs (ends (H++Y))) :
    minor z.M (ends X ++ dr (z.cs.map z.t)) (ends Y ++ dc (z.cs.map z.t)) ≠ 0 := by
  have split := ends_perm hp
  rw [ends_append] at split alt
  have ys := ends_sub hy
  have ker := exchange_free z.repr (ends H) (ends X) (ends Y) split ys.subset alt
  let ds := z.cs.map z.t
  have hx : (ends X).Sublist (ends H ++ ends X) := List.sublist_append_right _ _
  have nd : (ends X ++ ends Y ++ ends ds).Nodup := by
    have h := ((split.append_right (ends z.N)).append_right (ends ds)).nodup_iff.mp z.distinct
    exact h.sublist ((hx.append ys).append (.refl (ends ds)))
  have nd' := List.nodup_append.mp ((arrange X Y ds).nodup_iff.mpr nd)
  apply free_minor _ _ _ nd'.1 nd'.2.1 _ ker
  have eq1 := z.feasible.1
  have eq2 := alt.1
  have eq3 := split.length_eq
  simp only [dr,dc,List.length_map,List.length_append] at eq2 eq3 ⊢
  omega

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem exchange_price (z : Cert A rs G w B J) (H X Y : Pairs V)
    (hp : B.Perm (H++X)) (hy : Y.Sublist z.N)
    (alt : Basis A rs (ends (H++Y))) :
    price w B ≤ price w (H++Y) := by
  have hx : X ⊆ B := fun _ h => hp.mem_iff.mpr (List.mem_append.mpr (.inr h))
  have lower : price w X ≤ price w Y := by
    apply certified_exchange z.M z.a z.s z.q z.cs z.t w X Y _ _
      (arrange X Y _) (exchange_minor z H X Y hp hy alt) z.nonneg _
      (fun _ h => z.df1in _ (hx h)) (fun _ h => z.df1out _ (hy.subset h)) z.df2 z.df3
    intro j hj
    refine ⟨no_cross _ _ ?_, no_cross _ _ ?_, own_dummy _ _ _ _ z.hn hj (z.dummyCut j hj)⟩
    · exact fun e he => z.realCut j hj e (List.mem_append.mpr (.inl (hx he)))
    · exact fun e he => z.realCut j hj e (List.mem_append.mpr (.inr (hy.subset he)))
  rw [price_perm w hp,price_append,price_append]
  exact OrderedAdd.add_le_add (Std.IsPreorder.le_refl _) lower

/-- Every selector gives a subcollection of the *original* input pairs.
    Pair order does not have to agree with the inside/outside ordering. -/
def Minimum (A : R → V → F) (rs : List R) (G : Pairs V)
    (w : V × V → P) (B : Pairs V) : Prop :=
  (∃ N, G.Perm (B++N)) ∧ Basis A rs (ends B) ∧
    ∀ use : V × V → Bool, Basis A rs (ends (G.filter use)) →
      price w B ≤ price w (G.filter use)

theorem minimum_of_certificate (z : Cert A rs G w B J) : Minimum A rs G w B := by
  refine ⟨⟨z.N,z.part⟩, z.feasible, ?_⟩
  intro use alt
  have p := z.part.filter use
  rw [List.filter_append] at p
  have free := basis_perm A rs alt (ends_perm p)
  rw [price_perm w p]
  exact exchange_price z _ _ _ (filter_split B use) List.filter_sublist free

#print axioms basis_perm
#print axioms exchange_minor
#print axioms exchange_price
#print axioms minimum_of_certificate
end ParityTerminal
