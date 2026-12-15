import ParityCopyDual

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-! Step 1 through the normalized closing pass, including old untouched pairs.
All cut incidences are on a common set containing the reserved names. -/
namespace ParityAugPrice
open Lean.Grind ParityBR ParityBud ParityPeelPass ParityPeelMixed
  ParityInstall ParityAugment ParityNonzero ParityGateH ParityGateGeo
  ParityFixDual ParityCopyDual ParityGateSum ParityInsertAug ParityRank
variable {V K F P : Type} [Field F] [DecidableEq V] [IntModule P] [LE P] [LT P]
  [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {X Y B N B' N' H D E U W L Z : List V} {M M₁ : V → V → F}
  {xs ys : List (Gate V)} {m : V → V} {a : Tags V}
  {G : Graph V} {sup : V → V → Prop} (d : ParityTight.Dual G sup K P)

structure Plan (d : ParityTight.Dual G sup K P) (M : V → V → F)
    (B N B' N' H D E U W L Z : List V) (xs ys : List (Gate V)) : Prop where
  labels : ParityPeel.Labels B N B' N' D E U W (ys.map Gate.col) (ys.map Gate.row) H L Z
  data : Data M B B' D E U W (ys.map Gate.col) (ys.map Gate.row) xs ys
  rows : (xs.map Gate.row).Perm D
  cols : (xs.map Gate.col).Perm E
  fresh : ∀ p ∈ ys, p.row ∉ N++(E++W)
  post : ∀ j ∈ N'++(E++ys.map Gate.col), j ∉ (B'++(D++ys.map Gate.row))++W
  orient : ∀ p ∈ ys, ParitySelect.bias (L++U) (Z++W) p
  exactSupport : Realizes sup M (L++U) (Z++W)
  oldSupport : ∀ i ∈ B++(D++U), ∀ j ∈ N++(E++W), M i j ≠ 0 → sup i j
  oldEqual : ∀ p ∈ xs, sep d.S d.q d.cs p.row p.col = d.h p.row + d.h p.col
  geom : ∀ p ∈ ys, Geometry d.S d.cs p
  shape : ∀ p ∈ xs++ys, Shape d.S d.cs p
  cover : Cover d.S d.q d.cs (L++U) (Z++W) ys

def Updated (d : ParityTight.Dual G sup K P) (B N D E U W : List V)
    (xs ys : List (Gate V)) (a : Tags V) (m : V → V) (h : V → P) :=
  (∀ i ∈ (B++(D++U))++(N++(E++W)), h i = d.h i) ∧
  (∀ p ∈ ys, Rule (sep d.S d.q d.cs) h a m p) ∧
  let u := ParityPivotDual.col ((B++(D++U))++ys.map Gate.col) h
  ∀ p ∈ xs++ys, sep d.S d.q d.cs p.row p.col = -u p.row + u p.col

variable (z : Plan d M B N B' N' H D E U W L Z xs ys)
include z

omit [DecidableEq V] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem on_path :
    (L++U) ⊆ B++(D++U) ∧ (Z++W) ⊆ N++(E++W) := by
  constructor
  · intro i hi
    rcases List.mem_append.mp hi with l|u
    · exact List.mem_append.mpr (.inl (z.labels.old.mem_iff.mpr (List.mem_append.mpr (.inr l))))
    · simp [u]
  · intro i hi
    rcases List.mem_append.mp hi with l|w
    · exact List.mem_append.mpr (.inl (z.labels.inside l))
    · simp [w]

omit [DecidableEq V] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem off :
    ∀ p ∈ ys, p.row ∉ (B++(D++U))++(N++(E++W)) ∧ p.col ∉ (B++(D++U))++(N++(E++W)) := by
  intro p hp
  obtain ⟨r,c⟩ := z.data.new p hp
  constructor
  · intro h
    exact z.labels.fresh _ r (List.mem_append.mpr (.inl ((List.mem_append.mp h).resolve_right (z.fresh p hp))))
  · intro h
    rcases List.mem_append.mp h with b|n
    · exact ParityRestore.new_label z.labels b hp rfl
    · exact z.labels.sep _ n (List.mem_append.mpr (.inr c))

theorem initial (mat : Match G (fun i => i ∈ (L++U)++(Z++W)) m)
    (pair : Pair M (L++U) (Z++W) m) (sch : Schedule (L++U) (Z++W) m a ys) :
    ∃ h : V → P, Updated d B N D E U W xs ys a m h ∧
      Good (build a m M ys) ((B++(D++U))++ys.map Gate.col)
        ((N++(E++W))++ys.map Gate.row) (sep d.S d.q d.cs) h ∧
      let ex := ((L++U)++ys.map Gate.col)++((Z++W)++ys.map Gate.row)
      price h ex = 0 ∧ ∀ k ∈ d.cs, 0 < d.q k → pop (d.S k) ex % 2 = 0 := by
  have ⟨l,r⟩ := on_path d z
  have used : ∀ p ∈ ys, a.src p.row ∈ B++(D++U) ∧ m (a.src p.row) ∈ N++(E++W) :=
    fun _ hp => ⟨l (sch.fromRow _ hp), r (pair.row _ (sch.fromRow _ hp)).1⟩
  have away : ∀ p ∈ ys, ∀ t ∈ ys, p.row ≠ t.col := by
    intro p hp t ht e
    exact z.labels.fresh _ (z.data.new p hp).1 (List.mem_append.mpr (.inr (e.symm ▸ (z.data.new t ht).2)))
  obtain ⟨h,same,rules⟩ := ParityGateH.extend (sep d.S d.q d.cs) d.h a m sch.order away (off d z) used
  have info : ∀ p ∈ ys, Info d.S d.q d.cs h a m p := by
    intro p hp
    have c := sch.cross p hp
    refine ⟨z.geom p hp,z.shape p (List.mem_append.mpr (.inr hp)),rules p hp,c.1,c.2,?_⟩
    obtain ⟨x,y⟩ := used p hp
    rw [same _ (List.mem_append.mpr (.inl x)),same _ (List.mem_append.mpr (.inr y))]
    exact ((d.edge _ _).mp (mat.edge _ (List.mem_append.mpr (.inl (sch.fromRow _ hp))))).2
  have neg := fun p hp => ParityCopyDual.flip (info p hp)
  refine ⟨h,⟨same,rules,?_⟩,ParityCopyDual.all info used ?_,ParityGateSum.balance d
    (basic z.labels) mat z.cover ?_ neg⟩
  · intro u p hp
    dsimp only [u,ParityPivotDual.col]
    rcases List.mem_append.mp hp with x|y
    · obtain ⟨i,j⟩ := z.data.old p x
      have row : p.row ∈ B++(D++U) := by simp [i]
      have col : p.col ∈ N++(E++W) := by simp [j]
      rw [if_pos (List.mem_append.mpr (.inl row)),if_neg (z.labels.sep _ col),
        same _ (List.mem_append.mpr (.inl row)),same _ (List.mem_append.mpr (.inr col)),z.oldEqual _ x]
      grind
    · obtain ⟨i,j⟩ := z.data.new p y
      rw [if_neg (z.labels.fresh _ i),if_pos (List.mem_append.mpr (.inr j))]
      have := neg p y
      grind
  · intro i hi j hj ne
    rw [same _ (List.mem_append.mpr (.inl hi)),same _ (List.mem_append.mpr (.inr hj))]
    exact d.feasible _ _ (z.oldSupport _ hi _ hj ne)
  · intro i hi
    apply same
    exact List.mem_append.mpr ((List.mem_append.mp hi).imp (fun t => l t) (fun t => r t))


omit [DecidableEq V] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem right_board {j : V}
    (hj : j ∈ ((B'++(D++ys.map Gate.row))++W)++(N'++(E++ys.map Gate.col)))
    (out : j ∉ (B++(D++U))++ys.map Gate.col) :
    j ∈ (N++(E++W))++ys.map Gate.row := by
  have real (h : j ∈ B'++N') : j ∈ N :=
    (List.mem_append.mp (z.labels.live.mem_iff.mp h)).resolve_left (fun b => out (by simp [b]))
  simp only [List.mem_append] at hj out ⊢
  rcases hj with (((b|i|t)|w)|n|e|u)
  · exact .inl (.inl (real (by simp [b])))
  · exact False.elim (out (.inl (.inr (.inl i))))
  · exact .inr t
  · exact .inl (.inr (.inr w))
  · exact .inl (.inl (real (by simp [n])))
  · exact .inl (.inr (.inl e))
  · exact False.elim (out (.inr u))

theorem after (mat : Match G (fun i => i ∈ (L++U)++(Z++W)) m)
    (o : Only M (L++U) (Z++W) m) (sch : Schedule (L++U) (Z++W) m a ys)
    (full : Free (build a m M ys) ((L++U)++ys.map Gate.col) ((Z++W)++ys.map Gate.row))
    (prod : Product ((B++(D++U))++ys.map Gate.col) ((B'++(D++ys.map Gate.row))++W)
      (N'++(E++ys.map Gate.col)) (build a m M ys) M₁)
    (legalPass : legal (current B' N' D E (ys.map Gate.row) (ys.map Gate.col) M₁) (program xs ys)) :
    ∃ h : V → P, Updated d B N D E U W xs ys a m h ∧
      let u := ParityPivotDual.col ((B++(D++U))++ys.map Gate.col) h
      let next := current B' N' D E (ys.map Gate.row) (ys.map Gate.col) M₁
      Feas next (sep d.S d.q d.cs) u ∧ Feas (run next (program xs ys)) (sep d.S d.q d.cs) u := by
  obtain ⟨h,up,good,bal,ev⟩ := initial d z mat o.1 sch
  refine ⟨h,up,?_⟩
  intro u next
  have sz := (ParityNonzero.regular (basic z.labels) o).1
  have big : ((L++U)++ys.map Gate.col).length = ((Z++W)++ys.map Gate.row).length := by
    simp only [List.length_append,List.length_map] at sz ⊢; rw [sz]
  have ok : Feas next (sep d.S d.q d.cs) u := by
    intro i j ne
    change pad _ _ M₁ i j ≠ 0 at ne
    unfold pad at ne
    split at ne
    · next h =>
      exact ParityPivotDual.pivot (ParityCopyDual.complete d _)
        (ParityPeel.split_before z.labels) (ParityPeel.split_after z.labels)
        z.labels.before z.labels.after big (ParityPeel.outside z.labels) full prod
        (fun x hx j hj n => good _ hx _ (right_board d z hj n))
        (.refl _) bal ev (List.mem_append.mpr (.inl h.1)) h.2 (z.post _ h.2) ne
    · contradiction
  have inc : program xs ys ⊆ xs++ys := by
    intro p hp
    rcases List.mem_append.mp hp with e|e
    · exact List.mem_append.mpr (.inr e)
    · exact List.mem_reverse.mp e
  exact ⟨ok,ParityFixDual.preserve d.nonneg (fun _ hy => z.shape _ (inc hy))
    (fun _ hy => up.2.2 _ (inc hy)) ok legalPass⟩

#print axioms on_path
#print axioms off
#print axioms initial
#print axioms right_board
#print axioms after
end ParityAugPrice
