import ParityTerminal
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
An unpaired-dummy terminal certificate for weighted linear matroid parity.

Only odd dummy cuts and an aggregate price identity are needed. The list
'aux' arbitrarily zips dummy rows and columns for layout; there is NO
relationship between the number of dummy pairs and the number of cuts.
No blossom genealogy, own cut, or per-dummy price formula is required.
This proves a mathematical certificate theorem, not JSON parsing correctness.
-/
namespace TerminalOddCertificate
open Lean.Grind ParityBud ParityRank ParityOptimal ParityBridge ParityLayout

variable {R V F P J : Type} [Field F] [IntModule P] [LE P]

structure Proof (A : R → V → F) (rs : List R) (G : Pairs V)
    (w : V × V → P) (B : Pairs V) (J : Type) where
  N : Pairs V
  cuts : List J
  aux : Pairs V
  M : V → V → F
  K : V → V → F
  part : G.Perm (B++N)
  distinct : (ends B ++ ends N ++ ends aux).Nodup
  feasible : Basis A rs (ends B)
  repr : Represents A rs (ends B) (ends N) (dr aux) (dc aux) M K
  a : V → P
  q : J → P
  s : J → V → Bool
  realCut : ∀ j ∈ cuts, ∀ e ∈ B++N, s j e.1 = s j e.2
  oddCut : ∀ j ∈ cuts, pop (s j) (ends aux) % 2 = 1
  nonneg : ∀ j ∈ cuts, 0 ≤ q j
  df1in : ∀ e ∈ B, a e.1 + a e.2 = -(w e)
  df1out : ∀ e ∈ N, a e.1 + a e.2 = w e
  df2 : ∀ x y, M x y ≠ 0 → sep s q cuts x y ≤ a x + a y
  paid : price a (ends aux) = price q cuts

variable {A : R → V → F} {rs : List R} {G B : Pairs V} {w : V × V → P}

/-- Every old certificate supplies this weaker contract. -/
def forget (z : ParityTerminal.Cert A rs G w B J) : Proof A rs G w B J where
  N := z.N
  cuts := z.cs
  aux := z.cs.map z.t
  M := z.M
  K := z.K
  part := z.part
  distinct := z.distinct
  feasible := z.feasible
  repr := z.repr
  a := z.a
  q := z.q
  s := z.s
  realCut := z.realCut
  nonneg := z.nonneg
  df1in := z.df1in
  df1out := z.df1out
  df2 := z.df2
  paid := dummy_price z.a z.q z.cs z.t z.df3
  oddCut := by
    intro j hj
    have one := own_dummy _ _ _ _ z.hn hj (z.dummyCut j hj)
    rw [← crossing_parity, one]

variable [DecidableEq V]

theorem exchange_minor (z : Proof A rs G w B J) (H X Y : Pairs V)
    (hp : B.Perm (H++X)) (hy : Y.Sublist z.N)
    (alt : Basis A rs (ends (H++Y))) :
    minor z.M (ends X ++ dr z.aux) (ends Y ++ dc z.aux) ≠ 0 := by
  have split := ends_perm hp
  rw [ends_append] at split alt
  have ys := ends_sub hy
  have ker := exchange_free z.repr (ends H) (ends X) (ends Y) split ys.subset alt
  have hx : (ends X).Sublist (ends H ++ ends X) := List.sublist_append_right _ _
  have nd : (ends X ++ ends Y ++ ends z.aux).Nodup := by
    have h := ((split.append_right (ends z.N)).append_right (ends z.aux)).nodup_iff.mp z.distinct
    exact h.sublist ((hx.append ys).append (.refl (ends z.aux)))
  have nd' := List.nodup_append.mp ((arrange X Y z.aux).nodup_iff.mpr nd)
  apply free_minor _ _ _ nd'.1 nd'.2.1 _ ker
  have eq1 := z.feasible.1
  have eq2 := alt.1
  have eq3 := split.length_eq
  simp only [dr,dc,List.length_map,List.length_append] at eq2 eq3 ⊢
  omega

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem exchange_price (z : Proof A rs G w B J) (H X Y : Pairs V)
    (hp : B.Perm (H++X)) (hy : Y.Sublist z.N)
    (alt : Basis A rs (ends (H++Y))) :
    price w B ≤ price w (H++Y) := by
  have hx : X ⊆ B := fun _ h => hp.mem_iff.mpr (List.mem_append.mpr (.inr h))
  obtain ⟨m, hm, support⟩ := minor_matching z.M _ _ (exchange_minor z H X Y hp hy alt)
  have cov := hm.trans (arrange X Y z.aux)
  have odd : ∀ j ∈ z.cuts, pop (z.s j) (ends m) % 2 = 1 := by
    intro j hj
    have x0 := no_cross (z.s j) X
      (fun e he => z.realCut j hj e (List.mem_append.mpr (.inl (hx he))))
    have y0 := no_cross (z.s j) Y
      (fun e he => z.realCut j hj e (List.mem_append.mpr (.inr (hy.subset he))))
    rw [pop_perm _ cov,pop_append,pop_append]
    have px := crossing_parity (z.s j) X
    have py := crossing_parity (z.s j) Y
    have pd := z.oddCut j hj
    omega
  have lower := all_odd z.s z.q z.cuts m z.nonneg odd
  have upper := cost_dual (m:=m) (a:=z.a) (Q:=sep z.s z.q z.cuts)
    (fun e he => z.df2 _ _ (support e he))
  have rm := removed_price z.a w X (fun _ h => z.df1in _ (hx h))
  have ad := signed_price z.a w Y (fun _ h => z.df1out _ (hy.subset h))
  rw [price_perm z.a cov,price_append,price_append,rm,ad,z.paid] at upper
  rw [price_perm w hp,price_append,price_append]
  grind

theorem minimum (z : Proof A rs G w B J) : ParityTerminal.Minimum A rs G w B := by
  refine ⟨⟨z.N,z.part⟩,z.feasible,?_⟩
  intro use alt
  have p := z.part.filter use
  rw [List.filter_append] at p
  have free := ParityTerminal.basis_perm A rs alt (ends_perm p)
  rw [price_perm w p]
  exact exchange_price z _ _ _ (filter_split B use) List.filter_sublist free

#print axioms forget
#print axioms exchange_minor
#print axioms exchange_price
#print axioms minimum
end TerminalOddCertificate
