import ParityConnectBlock

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The witness Y is formed by replacing the interior of the enlarged
pivot by a balanced regular interior U. The pivot need not be unambiguous.
All assertions here concern the same matrix, after installing the copies. -/
namespace ParityConnectJoin
open Lean.Grind ParityBud ParityRank ParityBridge ParityOptimal ParityConverse
  ParityShieldTerm ParityShieldDet ParityConnectBlock
variable {V K F P : Type} [Field F] {M : V → V → F} {A B R C U W X Y : List V}
  {s : V → Bool} {S : K → V → Bool} {q : K → P} {cs : List K} {J : K} {a : V → P}

structure Regular (M : V → V → F) (X Y : List V) : Prop where
  nd : (X++Y).Nodup
  size : X.length = Y.length
  full : Free M X Y

theorem minor_ne [DecidableEq V] (h : Regular M X Y) : minor M X Y ≠ 0 :=
  free_minor _ _ _ (List.nodup_append.mp h.nd).1 (List.nodup_append.mp h.nd).2.1 h.size h.full

theorem groupRows [IntModule P] (a : V → P) (A B R C : List V) :
    price a ((A++R)++(B++C)) = price a (A++B) + price a (R++C) := by
  rw [price_perm _ (ParityLayout.grouping _ _ _ _), price_append]

theorem popRows (s : V → Bool) (A B R C : List V) :
    pop s ((A++R)++(B++C)) = pop s (A++B) + pop s (R++C) := by
  rw [pop_perm _ (ParityLayout.grouping _ _ _ _), pop_append]

theorem insideCount (A : List V) (h : ∀ i ∈ A, s i = true) : pop s A = A.length := by
  rw [ParityConnectGate.popLength,List.filter_eq_self.mpr h]

variable [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  (nn : ∀ k ∈ cs, 0 ≤ q k)
include nn

theorem lowerFloor (S : K → V → Bool) (xs : List V) :
    0 ≤ floorCost S q cs xs ∧
    (floorCost S q cs xs = 0 → ∀ k ∈ cs, 0 < q k → pop (S k) xs % 2 = 0) := by
  induction cs with
  | nil => simp [floorCost] <;> grind
  | cons k ks ih =>
    obtain ⟨low,rest⟩ := ih (fun _ e => nn _ (List.mem_cons_of_mem _ e))
    have n := nn k List.mem_cons_self
    have pre := copies_nonneg n (pop (S k) xs % 2)
    rw [floorCost]
    refine ⟨by grind,?_⟩
    intro eq j hj pos
    rcases List.mem_cons.mp hj with rfl|h
    · rcases (show pop (S j) xs % 2 = 0 ∨ pop (S j) xs % 2 = 1 by omega) with h|h
      · exact h
      · rw [h,copies,copies] at eq; grind
    · exact rest (by grind) _ h pos

theorem lowerRegular [DecidableEq V] (ok : Priced M X Y S q cs a) (reg : Regular M X Y) :
    0 ≤ price a (X++Y) ∧ (price a (X++Y) = 0 → price a (X++Y) = floorCost S q cs (X++Y) ∧
      ∀ k ∈ cs, 0 < q k → pop (S k) (X++Y) % 2 = 0) := by
  obtain ⟨es,p,orient,nz⟩ := ParityShieldDet.choose (minor_ne reg)
  have lo := (lower (S:=S) nn p).1
  have up := cost_dual (m:=es) (fun f hf => ok _ (orient f hf).1 _ (orient f hf).2 (nz f hf))
  rw [price_perm a p] at up
  obtain ⟨nonneg,even⟩ := lowerFloor nn S (X++Y)
  exact ⟨by grind,fun _ => ⟨by grind,even (by grind)⟩⟩

omit [OrderedAdd P] in
theorem floorAppend (even : ∀ k ∈ cs, 0 < q k → pop (S k) (R++C) % 2 = 0) (U W : List V) :
    floorCost S q cs ((U++R)++(W++C)) = floorCost S q cs (U++W) := by
  induction cs with
  | nil => rfl
  | cons k ks ih =>
    rw [floorCost,floorCost,ih (fun _ h => nn _ (List.mem_cons_of_mem _ h))
      (fun _ h => even _ (List.mem_cons_of_mem _ h)),popRows]
    by_cases e : 0 < q k
    · have := even k List.mem_cons_self e
      rw [show (pop (S k) (U++W) + pop (S k) (R++C)) % 2 = pop (S k) (U++W) % 2 by omega]
    · have := nn k List.mem_cons_self
      rw [show q k = 0 by grind,ParityTight.copies_zero,ParityTight.copies_zero]

variable [DecidableEq V] (mem : J ∈ cs) (pos : 0 < q J)
include mem pos

theorem extract
    (row : Split (S J) A R) (col : Split (S J) B C)
    (ok : Priced M (A++R) (B++C) S q cs a)
    (reg : Regular M (A++R) (B++C)) (freeCost : price a ((A++R)++(B++C)) = 0) :
    Regular M R C ∧ price a (R++C) = 0 ∧ ∀ k ∈ cs, 0 < q k → pop (S k) (R++C) % 2 = 0 := by
  obtain ⟨bal,even⟩ := (lowerRegular nn ok reg).2 freeCost
  have nz := minor_ne reg
  rw [diagonal nn mem pos ok bal (even J mem pos)] at nz
  obtain ⟨si,so⟩ := square row col reg.nd nz
  obtain ⟨fi,fo⟩ := (splitFree row col).mp (minor_free _ _ _ nz)
  have pair := List.nodup_append.mp ((ParityLayout.grouping _ _ _ _).nodup_iff.mp reg.nd)
  have ri : Regular M A B := ⟨pair.1,si,fi⟩
  have ro : Regular M R C := ⟨pair.2.1,so,fo⟩
  have li := (lowerRegular nn (fun i hi j hj =>
    ok i (List.mem_append.mpr (.inl hi)) j (List.mem_append.mpr (.inl hj))) ri).1
  obtain ⟨lo,charge⟩ := lowerRegular nn (fun i hi j hj =>
    ok i (List.mem_append.mpr (.inr hi)) j (List.mem_append.mpr (.inr hj))) ro
  rw [groupRows] at freeCost
  have zero : price a (R++C) = 0 := by grind
  exact ⟨ro,zero,(charge zero).2⟩

theorem replace
    (row : Split (S J) U R) (col : Split (S J) W C)
    (ok : Priced M (U++R) (W++C) S q cs a)
    (inside : Regular M U W) (bal : price a (U++W) = floorCost S q cs (U++W))
    (outside : Regular M R C) (zero : price a (R++C) = 0)
    (even : ∀ k ∈ cs, 0 < q k → pop (S k) (R++C) % 2 = 0) :
    Regular M (U++R) (W++C) ∧
      price a ((U++R)++(W++C)) = floorCost S q cs ((U++R)++(W++C)) := by
  have total : price a ((U++R)++(W++C)) = floorCost S q cs ((U++R)++(W++C)) := by
    rw [floorAppend nn even,groupRows,zero,bal]; grind
  have nd : ((U++R)++(W++C)).Nodup := by
    apply (ParityLayout.grouping _ _ _ _).nodup_iff.mpr
    refine List.nodup_append.mpr ⟨inside.nd,outside.nd,?_⟩
    intro i hi j hj e
    subst j
    have p := (List.mem_append.mp hi).elim (row.1 _) (col.1 _)
    have r := (List.mem_append.mp hj).elim (row.2 _) (col.2 _)
    grind
  have size : (U++R).length = (W++C).length := by
    rw [List.length_append,List.length_append,inside.size,outside.size]
  have par : pop (S J) ((U++R)++(W++C)) % 2 = 0 := by
    have e := even _ mem pos
    rw [popRows,pop_append,insideCount _ row.1,insideCount _ col.1,inside.size]
    omega
  refine ⟨⟨nd,size,minor_free _ _ _ ?_⟩,total⟩
  rw [diagonal nn mem pos ok total par]
  exact free_minor _ _ _ (List.nodup_append.mp nd).1 (List.nodup_append.mp nd).2.1
    size ((splitFree row col).mpr ⟨inside.full,outside.full⟩)

theorem joined
    (row : Split (S J) A R) (col : Split (S J) B C)
    (ok : Priced M (A++R) (B++C) S q cs a)
    (pivot : Regular M (A++R) (B++C)) (freeCost : price a ((A++R)++(B++C)) = 0)
    (u : ∀ i ∈ U, S J i = true) (w : ∀ i ∈ W, S J i = true)
    (eligible : Priced M (U++R) (W++C) S q cs a)
    (inside : Regular M U W) (bal : price a (U++W) = floorCost S q cs (U++W)) :
    Regular M (U++R) (W++C) ∧
      price a ((U++R)++(W++C)) = floorCost S q cs ((U++R)++(W++C)) := by
  obtain ⟨ext,zero,even⟩ := extract nn mem pos row col ok pivot freeCost
  exact replace nn mem pos ⟨u,row.2⟩ ⟨w,col.2⟩ eligible inside bal ext zero even

#print axioms minor_ne
#print axioms groupRows
#print axioms popRows
#print axioms insideCount
#print axioms lowerFloor
#print axioms lowerRegular
#print axioms floorAppend
#print axioms extract
#print axioms replace
#print axioms joined
end ParityConnectJoin
