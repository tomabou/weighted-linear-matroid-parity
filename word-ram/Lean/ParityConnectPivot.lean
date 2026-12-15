import ParityConnectJoin

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The three exchanges are sides of the same triangle of bases. The price
identity and each parity identity therefore telescope directly, without an
extra assumption on how the output mask is formed. -/
namespace ParityConnectPivot
open Lean.Grind ParityBud ParityRank ParityBridge ParityOptimal ParityConverse
  ParityShieldTerm ParityShieldDet ParityConnectBlock ParityConnectJoin ParityPivotDual
  ParityInsertAug ParityPeelPass ParityFixDual
variable {V K F P : Type} [Field F] {M G N : V → V → F}
  {O T Alt A B U W X Y : List V} {S : K → V → Bool} {q : K → P} {cs : List K} {J : K}
  {a : V → P} {ps : List (Gate V)}

structure Exchange (O T A B : List V) : Prop where
  parts : ∃ H, O.Perm (H++A) ∧ T.Perm (H++B)
  fresh : ∀ b ∈ B, b ∉ O

theorem parity (z : Exchange O T A B) (s : V → Bool) :
    (pop s O + pop s T) % 2 = pop s (A++B) % 2 := by
  obtain ⟨h,l,r⟩ := z.parts
  rw [pop_perm _ l,pop_perm _ r,pop_append,pop_append,pop_append]
  omega

theorem nodup (z : Exchange O T A B) (n : O.Nodup) (b : B.Nodup) : T.Nodup := by
  obtain ⟨h,l,r⟩ := z.parts
  exact r.nodup_iff.mpr (List.nodup_append.mpr
    ⟨(List.nodup_append.mp (l.nodup_iff.mp n)).1,b,
      fun i hi j hj e => z.fresh j hj (e ▸ l.mem_iff.mpr (List.mem_append.mpr (.inl hi)))⟩)

theorem exchangeND (z : Exchange O T A B) (n : O.Nodup) (b : T.Nodup) :
    (A++B).Nodup := by
  obtain ⟨h,l,r⟩ := z.parts
  exact List.nodup_append.mpr ⟨(List.nodup_append.mp (l.nodup_iff.mp n)).2.1,
    (List.nodup_append.mp (r.nodup_iff.mp b)).2.1,
    fun i hi j hj e => z.fresh j hj (e ▸ l.mem_iff.mpr (List.mem_append.mpr (.inr hi)))⟩

theorem length (z : Exchange O T A B) : O.length = T.length ↔ A.length = B.length := by
  obtain ⟨h,l,r⟩ := z.parts
  rw [l.length_eq,r.length_eq,List.length_append,List.length_append]
  omega

variable [DecidableEq V]

theorem pivoted (first : Exchange O T A B) (second : Exchange O Alt U W)
    (last : Exchange T Alt X Y)
    (on : O.Nodup) (size : A.length = B.length) (tn : T.Nodup)
    (pre : Regular M U W) (prod : Product O T Y M G)
    (pad : ∀ i ∈ X, ∀ j ∈ Y, N i j = G i j) : Regular N X Y := by
  have an := nodup second on (List.nodup_append.mp pre.nd).2.1
  have sz := (length last).mp (((length first).mpr size).symm.trans ((length second).mpr pre.size))
  obtain ⟨h,l,r⟩ := second.parts
  obtain ⟨d,m,t⟩ := last.parts
  refine ⟨exchangeND last tn an,sz,ParityShieldDet.restrict ?_ pad⟩
  exact ParityPeel.complement prod m (fun _ h => h)
    (ParityPeel.chart_basis l (t.symm.trans r) on (t.nodup_iff.mp an)
      pre.size second.fresh pre.full)

variable [IntModule P]

theorem pay (z : Exchange O T A B) (a : V → P) :
    price (col O a) O + price a (A++B) = price (col O a) T := by
  obtain ⟨h,l,r⟩ := z.parts
  have c := cancel a (X:=O) (H:=A) (fun _ e => l.mem_iff.mpr (List.mem_append.mpr (.inr e)))
  rw [price_perm _ l,price_perm _ r,price_append,price_append,price_append,outside a z.fresh]
  grind

omit [DecidableEq V] in
theorem endPay (z : Exchange T Alt X Y) (u : V → P) :
    price u T + (price (fun i => -u i) X + price u Y) = price u Alt := by
  have c : price (fun i => -u i) X + price u X = 0 := by
    clear z
    induction X with
    | nil => change (0:P) + 0 = 0; grind
    | cons i xs ih =>
      change -u i + price (fun i => -u i) xs + (u i + price u xs) = 0
      grind
  obtain ⟨h,l,r⟩ := z.parts
  rw [price_perm _ l,price_perm _ r,price_append,price_append]
  grind

variable [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

omit [DecidableEq V] [OrderedAdd P] in
theorem sameFloor (nn : ∀ k ∈ cs, 0 ≤ q k)
    (first : Exchange O T A B) (second : Exchange O Alt U W)
    (last : Exchange T Alt X Y)
    (even : ∀ k ∈ cs, 0 < q k → pop (S k) (A++B) % 2 = 0) :
    floorCost S q cs (X++Y) = floorCost S q cs (U++W) := by
  induction cs with
  | nil => rfl
  | cons k ks ih =>
    rw [floorCost,floorCost,ih (fun _ h => nn _ (List.mem_cons_of_mem _ h))
      (fun _ h => even _ (List.mem_cons_of_mem _ h))]
    by_cases e : 0 < q k
    · have v := even _ List.mem_cons_self e
      have h := parity first (S k)
      have m := parity second (S k)
      have l := parity last (S k)
      rw [show pop (S k) (X++Y) % 2 = pop (S k) (U++W) % 2 by omega]
    · have := nn k List.mem_cons_self
      rw [show q k = 0 by grind,ParityTight.copies_zero,ParityTight.copies_zero]

omit [OrderedAdd P] in
theorem paid (nn : ∀ k ∈ cs, 0 ≤ q k)
    (first : Exchange O T A B) (second : Exchange O Alt U W)
    (last : Exchange T Alt X Y)
    (zero : price a (A++B) = 0)
    (even : ∀ k ∈ cs, 0 < q k → pop (S k) (A++B) % 2 = 0)
    (bal : price a (U++W) = floorCost S q cs (U++W)) :
    let u := col O a
    price (fun i => -u i) X + price u Y = floorCost S q cs (X++Y) := by
  rw [sameFloor nn first second last even,←bal]
  have p := pay first a
  have r := pay second a
  have t := endPay last (col O a)
  grind

omit [DecidableEq V] [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem position (sh : ∀ p ∈ ps, Shape S cs p) (mem : J ∈ cs)
    (inside : ∀ i ∈ X++Y, S J i = true)
    (allRows : ∀ p ∈ ps, S J p.row = true → p.row ∈ X)
    (allCols : ∀ p ∈ ps, S J p.col = true → p.col ∈ Y) :
    ∀ p ∈ ps, ParityWitnessPass.position (S J) X Y p := by
  intro p hp
  cases r : S J p.row <;> cases c : S J p.col
  · exact .inr ⟨r,c⟩
  · refine .inl ⟨.inr ?_,.inl (allCols _ hp c)⟩
    intro i hi
    have h := sh _ hp _ mem (by simp [r,c]) i
    have e := inside i (List.mem_append.mpr (.inl hi))
    grind
  · refine .inl ⟨.inl (allRows _ hp r),.inr ?_⟩
    intro i hi
    exact (sh _ hp _ mem (by simp [r,c]) i).mp
      ((inside i (List.mem_append.mpr (.inr hi))).trans r.symm)
  · exact .inl ⟨.inl (allRows _ hp r),.inl (allCols _ hp c)⟩

#print axioms parity
#print axioms nodup
#print axioms exchangeND
#print axioms length
#print axioms pivoted
#print axioms pay
#print axioms endPay
#print axioms sameFloor
#print axioms paid
#print axioms position
end ParityConnectPivot
