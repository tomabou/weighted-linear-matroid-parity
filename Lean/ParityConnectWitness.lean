import ParityConnectPad
import ParityShieldRound

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! All witnesses below use the very copy matrix and prices in one
augmentation output. The only matching input is on the old interior.
No matching on P* or Y, or regularity/price condition on X, is imported. -/
namespace ParityConnectWitness
open Lean.Grind ParityBud ParityRank ParityBridge ParityOptimal ParityConverse
  ParityShieldTerm ParityConnectBlock ParityConnectJoin ParityConnectPivot
  ParityInsertAug ParityPeelPass ParityFixDual ParityAugPrice ParityAugment
  ParityPeelMixed ParityInstall ParityNonzero ParityBR ParitySelect ParityRound
variable {V K F P R : Type} [Field F] [DecidableEq V] [IntModule P] [LE P] [LT P]
    [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {B N B' N' D E U W H L Z : List V} {xs ys : List (Gate V)}
    {M G₁ : V → V → F} {G : Graph V} {A : R → V → F} {rs : List R}
    {d : ParityTight.Dual G (edge M (B++(D++U)) (N++(E++W))) K P}
    {m : V → V} {a : Tags V} {h : V → P}
    (z : Plan d M B N B' N' H D E U W L Z xs ys)
    (mat : Match G (fun i => i ∈ (L++U)++(Z++W)) m)
    (o : Only M (L++U) (Z++W) m)
    (sch : Schedule (L++U) (Z++W) m a ys)
    (up : Updated d B N D E U W xs ys a m h)

include z mat o sch up in
theorem priced :
    ParityCopyDual.Good (build a m M ys) ((B++(D++U))++ys.map Gate.col)
      ((N++(E++W))++ys.map Gate.row) (sep d.S d.q d.cs) h ∧
    let ex := ((L++U)++ys.map Gate.col)++((Z++W)++ys.map Gate.row)
    price h ex = 0 ∧ ∀ k ∈ d.cs, 0 < d.q k → pop (d.S k) ex % 2 = 0 := by
  have ⟨l,r⟩ := on_path d z
  have used : ∀ p ∈ ys, a.src p.row ∈ B++(D++U) ∧ m (a.src p.row) ∈ N++(E++W) :=
    fun _ hp => ⟨l (sch.fromRow _ hp), r (o.1.row _ (sch.fromRow _ hp)).1⟩
  have info : ∀ p ∈ ys, ParityCopyDual.Info d.S d.q d.cs h a m p := by
    intro p hp
    have c := sch.cross p hp
    refine ⟨z.geom p hp,z.shape p (List.mem_append.mpr (.inr hp)),up.2.1 p hp,c.1,c.2,?_⟩
    obtain ⟨x,y⟩ := used p hp
    rw [up.1 _ (List.mem_append.mpr (.inl x)),up.1 _ (List.mem_append.mpr (.inr y))]
    exact ((d.edge _ _).mp (mat.edge _ (List.mem_append.mpr (.inl (sch.fromRow _ hp))))).2
  refine ⟨ParityCopyDual.all info used ?_,ParityGateSum.balance d (basic z.labels) mat
    z.cover ?_ (fun _ hp => ParityCopyDual.flip (info _ hp))⟩
  · intro i hi j hj ne
    rw [up.1 _ (List.mem_append.mpr (.inl hi)),up.1 _ (List.mem_append.mpr (.inr hj))]
    exact d.feasible _ _ (z.oldSupport _ hi _ hj ne)
  · intro i hi
    apply up.1
    exact List.mem_append.mpr ((List.mem_append.mp hi).imp (fun t => l t) (fun t => r t))

variable {I F₀ R₀ C₀ V₀ V₁ Alt X Y : List V} {J : K}

structure Request (d : ParityTight.Dual G (edge M (B++(D++U)) (N++(E++W))) K P)
    (B' N' L Z : List V) (xs ys : List (Gate V)) (J : K)
    (I F₀ R₀ C₀ V₀ V₁ Alt X Y : List V) : Prop where
  mem : J ∈ d.cs
  positive : 0 < d.q J
  rows : ((L++U)++ys.map Gate.col).Perm (I++R₀)
  cols : ((Z++W)++ys.map Gate.row).Perm (F₀++C₀)
  rowSide : Split (d.S J) I R₀
  colSide : Split (d.S J) F₀ C₀
  preRows : V₀ ⊆ B++(D++U)
  preCols : V₁ ⊆ N++(E++W)
  inRows : ∀ i ∈ V₀, d.S J i = true
  inCols : ∀ j ∈ V₁, d.S J j = true
  distinct : (V₀++V₁).Nodup
  interior : ParityConnectPad.Padded d (V₀++V₁)
  second : Exchange ((B++(D++U))++ys.map Gate.col) Alt (V₀++R₀) (V₁++C₀)
  last : Exchange ((B'++(D++ys.map Gate.row))++W) Alt X Y
  postRows : X ⊆ B'++(D++ys.map Gate.row)
  postCols : Y ⊆ N'++(E++ys.map Gate.col)
  contained : ∀ i ∈ X++Y, d.S J i = true
  dummyRows : ∀ p ∈ xs++ys, d.S J p.row = true → p.row ∈ X
  dummyCols : ∀ p ∈ xs++ys, d.S J p.col = true → p.col ∈ Y

variable (w : Request d B' N' L Z xs ys J I F₀ R₀ C₀ V₀ V₁ Alt X Y)

include z w up in
theorem oldInterior :
    Regular (build a m M ys) V₀ V₁ ∧ price h (V₀++V₁) = floorCost d.S d.q d.cs (V₀++V₁) := by
  have nd : ∀ i ∈ B++(D++U), i ∉ N++(E++W) :=
    fun _ hi hj => z.labels.sep _ hj (List.mem_append.mpr (.inl hi))
  have exactE : Realizes (edge M (B++(D++U)) (N++(E++W))) M V₀ V₁ := by
    have l (i) (hi : i ∈ V₀++V₁) : i ∈ B++(D++U) ↔ i ∈ V₀ :=
      ⟨fun e => (List.mem_append.mp hi).resolve_right (fun f => nd _ e (w.preCols f)),
        fun e => w.preRows e⟩
    have r (i) (hi : i ∈ V₀++V₁) : i ∈ N++(E++W) ↔ i ∈ V₁ :=
      ⟨fun e => (List.mem_append.mp hi).resolve_left (fun f => nd _ (w.preRows f) e),
        fun e => w.preCols e⟩
    intro i hi j hj
    unfold edge
    rw [l _ hi,l _ hj,r _ hi,r _ hj]
  obtain ⟨_,matchG,only⟩ := forced d exactE w.distinct
    (ParityConnectPad.interior d w.distinct nd w.interior)
  obtain ⟨len,nonzero⟩ := ParityNonzero.regular w.distinct only
  refine ⟨⟨w.distinct,len,ParityShieldDet.restrict (minor_free _ _ _ nonzero) ?_⟩,?_⟩
  · intro i hi j hj
    exact ParityInstall.keep _ _ _ _ _ (fun _ hp => ParityRestore.new_label z.labels (w.preRows hi) hp)
      (fun p hp e => z.fresh p hp (e ▸ w.preCols hj))
  · rw [←ParityShieldPrice.graph d w.distinct matchG]
    unfold price
    exact congrArg List.sum (List.map_congr_left (fun _ he =>
      up.1 _ (List.mem_append.mpr ((List.mem_append.mp he).imp
        (fun t => w.preRows t) (fun t => w.preCols t)))))

def GoodWitness (out : V → V → F) (S : K → V → Bool) (q : K → P) (cs : List K)
    (u : V → P) (X Y : List V) :=
  Regular out X Y ∧ price (fun i => -u i) X + price u Y = floorCost S q cs (X++Y)

include z mat o sch up w in
theorem moved
    (full : Free (build a m M ys) ((L++U)++ys.map Gate.col) ((Z++W)++ys.map Gate.row))
    (prod : Product ((B++(D++U))++ys.map Gate.col) ((B'++(D++ys.map Gate.row))++W)
      Y (build a m M ys) G₁)
    (ok : Feas (current B' N' D E (ys.map Gate.row) (ys.map Gate.col) G₁)
      (sep d.S d.q d.cs) (ParityPivotDual.col ((B++(D++U))++ys.map Gate.col) h))
    (legalPass : legal (current B' N' D E (ys.map Gate.row) (ys.map Gate.col) G₁)
      (program xs ys)) :
    GoodWitness (run (current B' N' D E (ys.map Gate.row) (ys.map Gate.col) G₁)
      (program xs ys)) d.S d.q d.cs (ParityPivotDual.col ((B++(D++U))++ys.map Gate.col) h) X Y := by
  obtain ⟨good,zero,even⟩ := priced z mat o sch up
  obtain ⟨pre,preBal⟩ := oldInterior z up w
  have pr := w.rows.append w.cols
  rw [price_perm _ pr] at zero
  have left : I++R₀ ⊆ (B++(D++U))++ys.map Gate.col := fun _ h₀ =>
    List.mem_append.mpr ((List.mem_append.mp (w.rows.mem_iff.mpr h₀)).imp
      (fun x => (on_path d z).1 x) id)
  have right : F₀++C₀ ⊆ (N++(E++W))++ys.map Gate.row := fun _ h₀ =>
    List.mem_append.mpr ((List.mem_append.mp (w.cols.mem_iff.mpr h₀)).imp
      (fun x => (on_path d z).2 x) id)
  have size : (I++R₀).length = (F₀++C₀).length := by
    have sz := (ParityNonzero.regular (basic z.labels) o).1
    rw [←w.rows.length_eq,←w.cols.length_eq]
    simp only [List.length_append,List.length_map] at sz ⊢; rw [sz]
  have pivotReg : Regular (build a m M ys) (I++R₀) (F₀++C₀) :=
    ⟨pr.nodup_iff.mp (disjoint z.labels),size,ParityPeel.reorder full w.rows w.cols⟩
  have v : V₀++R₀ ⊆ (B++(D++U))++ys.map Gate.col := by
    intro i hi
    rcases List.mem_append.mp hi with e|e
    · exact List.mem_append.mpr (.inl (w.preRows e))
    · exact left (List.mem_append.mpr (.inr e))
  have t : V₁++C₀ ⊆ (N++(E++W))++ys.map Gate.row := by
    intro i hi
    rcases List.mem_append.mp hi with e|e
    · exact List.mem_append.mpr (.inl (w.preCols e))
    · exact right (List.mem_append.mpr (.inr e))
  obtain ⟨alt,bal⟩ := joined d.nonneg w.mem w.positive w.rowSide w.colSide
    (fun i hi j hj => good i (left hi) j (right hj)) pivotReg zero w.inRows w.inCols
    (fun i hi j hj => good i (v hi) j (t hj)) pre preBal
  have first : Exchange ((B++(D++U))++ys.map Gate.col) ((B'++(D++ys.map Gate.row))++W)
      (I++R₀) (F₀++C₀) := by
    refine ⟨⟨_,(ParityPeel.split_before z.labels).trans (w.rows.append_left _),
      (ParityPeel.split_after z.labels).trans (w.cols.append_left _)⟩,?_⟩
    exact fun _ he => ParityPeel.outside z.labels _ (w.cols.mem_iff.mpr he)
  have p := pivoted first w.second w.last z.labels.before size z.labels.after alt prod
    (N:=current B' N' D E (ys.map Gate.row) (ys.map Gate.col) G₁)
    (fun _ hi _ hj => if_pos ⟨w.postRows hi,w.postCols hj⟩)
  have priceEq := paid d.nonneg first w.second w.last zero
    (fun k hk pos => (pop_perm _ pr) ▸ even k hk pos) bal
  have sub : program xs ys ⊆ xs++ys := by
    intro p hp
    rcases List.mem_append.mp hp with e|e
    · exact List.mem_append.mpr (.inr e)
    · exact List.mem_reverse.mp e
  have shape := fun p hp => z.shape p (sub hp)
  have loc := position shape w.mem w.contained
    (fun p hp => w.dummyRows p (sub hp)) (fun p hp => w.dummyCols p (sub hp))
  have nz := ParityWitnessPass.preserved d.nonneg shape (fun p hp => up.2.2 p (sub hp))
    ok legalPass w.mem w.positive w.contained loc p.nd p.size priceEq (minor_ne p)
  exact ⟨⟨p.nd,p.size,minor_free _ _ _ nz⟩,priceEq⟩

#print axioms priced
#print axioms oldInterior
#print axioms moved
end ParityConnectWitness
