import ParityInsertFlow

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
# Rebase through a block pivot including newly copied and removed dummies

An input row is a linear functional on the extended columns, taking the
value zero on dummy *columns*. Dummy row coefficients need not vanish.
Newly copied rows get coefficient zero for this functional. A block pivot
moves them into the new dummy columns, and deleted rows have value zero.
-/
namespace ParityInsertAug
open Lean.Grind ParityRank ParityBridge ParityConverse ParityProjection
variable {R V F : Type} [Field F]
variable {A : R → V → F} {rs : List R} {B N D E : List V} {M K : V → V → F}

def val (M : V → V → F) (X : List V) (u : V → F) (j : V) :=
  lin X (fun i => u i * M i j)

theorem through (M : V → V → F) (X Y : List V) (u v : V → F) :
    lin Y (fun j => val M X u j * v j) =
      lin X (fun i => u i * mv M Y v i) := by
  simp only [val,mv,←lin_right,←lin_left]
  rw [swap_lin]
  apply congr_lin
  intro i _
  apply congr_lin
  intro j _
  grind

variable [DecidableEq V]
theorem transpose_free (hd : D.Nodup) (he : E.Nodup)
    (eq : D.length = E.length) (hf : Free M D E) :
    Free (turn M) E D := by
  intro u hz x hx
  let b := fun i => if i=x then (1:F) else 0
  obtain ⟨v,hv⟩ := free_solve M D E he eq hf b
  have vv : ∀ j ∈ E, val M D u j = 0 := by
    intro j hj
    rw [←hz j hj]
    apply congr_lin
    intro i _
    rw [turn]
    grind
  have h := through M D E u v
  rw [zero_lin E _ (by intro j hj; rw [vv j hj]; grind)] at h
  have t : lin D (fun i => u i * mv M E v i) =
      lin D (fun i => (if x=i then (1:F) else 0)*u i) := by
    apply congr_lin
    intro i hi
    have hv' : mv M E v i = b i := hv i hi
    rw [hv']; unfold b
    grind
  rw [t,ParityCheck.pick D u x hx hd] at h
  exact h.symm

/-- Input row weights on real rows and an extension to the dummy rows. -/
def Chart (A : R → V → F) (rs : List R) (B N D E : List V) (M : V → V → F) :=
  ∀ i ∈ rs, ∃ u : V → F, (∀ x ∈ B, u x = A i x) ∧
    (∀ y ∈ N, val M (B++D) u y = A i y) ∧ (∀ e ∈ E, val M (B++D) u e = 0)

omit [DecidableEq V] in
theorem eliminate (A : R → V → F) (i : R) (B D E : List V) (M K : V → V → F)
    (u : V → F) (y : V) (hu : ∀ x ∈ B, u x = A i x)
    (he : ∀ e ∈ E, val M (B++D) u e = 0)
    (solve : ∀ x ∈ D, mv M E (fun e => K e y) x = M x y) :
    mv A B (fun x => sch M K E x y) i = val M (B++D) u y := by
  have hz := through M (B++D) E u (fun e => K e y)
  rw [zero_lin E _ (by intro e h; rw [he e h]; grind)] at hz
  have h : lin (B++D) (fun x => u x*sch M K E x y) = val M (B++D) u y := by
    have h₁ := lin_add (B++D) (fun x => u x*sch M K E x y)
      (fun x => u x*mv M E (fun e => K e y) x)
    rw [←hz] at h₁
    have z : lin (B++D) (fun x => u x*M x y) =
        lin (B++D) (fun x => u x*sch M K E x y + u x*mv M E (fun e => K e y) x) := by
      apply congr_lin
      intro x _
      rw [sch]
      grind
    rw [h₁] at z
    unfold val
    rw [z]
    grind
  rw [lin_append,zero_lin D _ (by intro x hx; rw [sch,solve x hx]; grind)] at h
  have eq : mv A B (fun x => sch M K E x y) i = lin B (fun x => u x*sch M K E x y) := by
    apply congr_lin
    intro x hx
    rw [hu x hx]
  rw [eq]
  grind

theorem chart (h : Represents A rs B N D E M K)
    (hd : (B++D).Nodup) (he : E.Nodup) (eq : D.length = E.length) :
    Chart A rs B N D E M := by
  intro i hi
  have nd := (List.nodup_append.mp hd).2.1
  obtain ⟨v,hv⟩ := free_solve (turn M) E D nd eq.symm (transpose_free nd he eq h.pivot)
    (fun e => -val M B (A i) e)
  let u := fun x => if x ∈ B then A i x else v x
  have hu : ∀ x ∈ B, u x = A i x := fun _ hx => if_pos hx
  have hz : ∀ e ∈ E, val M (B++D) u e = 0 := by
    intro e ha
    have hb : val M B u e = val M B (A i) e :=
      congr_lin _ (fun x hx => by rw [hu x hx])
    have ht : val M D u e = dot (turn M) D v e := by
      apply congr_lin
      intro x hx
      rw [show u x = v x from if_neg (no_overlap hd hx),turn]
      grind
    change lin (B++D) _ = _
    rw [lin_append]
    change val M B u e + val M D u e = 0
    rw [hb,ht,hv _ ha]
    grind
  exact ⟨u,hu,fun y hy => (eliminate A i B D E M K u y hu hz
    (fun x hx => h.solve x hx y hy)).symm.trans (h.real i hi y hy),hz⟩

theorem reconstruct (h : Chart A rs B N D E M) (he : E.Nodup)
    (eq : D.length = E.length) (hf : Free M D E) :
    ∃ K, Represents A rs B N D E M K := by
  have sol := fun y => free_solve M D E he eq hf (fun x => M x y)
  let K := fun e y => Classical.choose (sol y) e
  have solve : ∀ y, ∀ x ∈ D, mv M E (fun e => K e y) x = M x y :=
    fun y => Classical.choose_spec (sol y)
  refine ⟨K,hf,fun x hx y _ => solve y x hx,?_⟩
  intro i hi y hy
  obtain ⟨u,hu,hv,hz⟩ := h i hi
  exact (eliminate A i B D E M K u y hu hz (solve y)).trans (hv y hy)


def column (X : List V) (M : V → V → F) (i j : V) :=
  if j ∈ X then if j=i then 1 else 0 else M i j

/-- Product test for an arbitrary block pivot, expressed in the old basis.
Only surviving new columns need to be tested. -/
def Product (X Y L : List V) (M G : V → V → F) :=
  ∀ i ∈ X, ∀ j ∈ L, column X M i j = val G Y (column X M i) j

theorem relation {X Y L : List V} {G : V → V → F} (hp : Product X Y L M G)
    (u : V → F) {j : V} (hj : j ∈ L) :
    val (column X M) X u j = val G Y (val (column X M) X u) j := by
  have eq : val (column X M) X u j = lin X (fun i => u i*val G Y (column X M i) j) := by
    apply congr_lin
    intro i hi
    rw [hp i hi j hj]
  rw [eq]
  simp only [val,←lin_left,←lin_right]
  rw [swap_lin]
  apply congr_lin
  intro x _
  apply congr_lin
  intro i _
  grind

theorem coord {X : List V} {x : V} (u : V → F) (M : V → V → F)
    (hx : x ∈ X) (hn : X.Nodup) :
    val (column X M) X u x = u x := by
  rw [←ParityCheck.pick X u x hx hn]
  apply congr_lin
  intro i _
  simp only [column,if_pos hx]
  grind

variable {B' N' U W J T : List V} {G : V → V → F}

/-- U,W are old dummies that disappear in the augmentation. J,T are
new dummy coordinates initially appended as rows and columns respectively.
After the pivot W are deleted rows, U deleted columns, T retained rows,
and J retained columns. D,E retain their old sides. -/
theorem transfer (hc : Chart A rs B N (D++U) (E++W) M)
    (hn : ((B++(D++U))++J).Nodup)
    (sep : ∀ j ∈ N++(E++W), j ∉ (B++(D++U))++J)
    (real : B'++N' ⊆ B++N)
    (hp : Product ((B++(D++U))++J) ((B'++(D++T))++W) (N'++(E++J)) M G) :
    Chart A rs B' N' (D++T) (E++J) G := by
  intro i hi
  obtain ⟨u,hu,hv,hz⟩ := hc i hi
  let X := B++(D++U)
  let Y := X++J
  let v := fun j => if j ∈ X then u j else 0
  let p := val (column Y M) Y v
  have old : ∀ j ∈ N++(E++W), p j = val M X u j := by
    intro j hj
    have he : j ∉ Y := sep j hj
    unfold p Y val
    rw [lin_append]
    rw [zero_lin J _ (by
      intro x hx
      have e : v x = 0 := if_neg (no_overlap hn hx)
      rw [e]
      grind)]
    have eq : lin X (fun x => v x*column (X++J) M x j) = lin X (fun x => u x*M x j) := by
      apply congr_lin
      intro x hx
      rw [show v x = u x from if_pos hx,column,if_neg he]
    rw [eq]
    grind
  have copy : ∀ j ∈ B'++N', p j = A i j := by
    intro j hj
    rcases List.mem_append.mp (real hj) with hb|hm
    · have hjx : j ∈ X := List.mem_append.mpr (.inl hb)
      have hjy : j ∈ Y := List.mem_append.mpr (.inl hjx)
      exact (coord v M hjy hn).trans ((show v j = u j from if_pos hjx).trans (hu _ hb))
    · exact (old _ (List.mem_append.mpr (.inl hm))).trans (hv _ hm)
  have gone : ∀ j ∈ E++W, p j = 0 :=
    fun j hj => (old _ (List.mem_append.mpr (.inr hj))).trans (hz j hj)
  have col : ∀ j ∈ N'++(E++J), val G (B'++(D++T)) p j = p j := by
    intro j hj
    have eq : p j = val G ((B'++(D++T))++W) p j := relation hp v hj
    have he : val G W p j = 0 := by
      apply zero_lin
      intro x hx
      rw [gone _ (List.mem_append.mpr (.inr hx))]
      grind
    have hsplit : p j = val G (B'++(D++T)) p j + val G W p j :=
      eq.trans (lin_append _ _ _)
    rw [he] at hsplit
    grind
  refine ⟨p,fun j hj => copy _ (List.mem_append.mpr (.inl hj)),?_,?_⟩
  · intro j hj
    exact (col _ (List.mem_append.mpr (.inl hj))).trans (copy _ (List.mem_append.mpr (.inr hj)))
  · intro j hj
    rw [col _ (List.mem_append.mpr (.inr hj))]
    rcases List.mem_append.mp hj with he|hm
    · exact gone _ (List.mem_append.mpr (.inl he))
    · have hjy : j ∈ Y := List.mem_append.mpr (.inr hm)
      exact (coord v M hjy hn).trans (show v j = 0 from if_neg (no_overlap hn hm))

theorem augment (rep : Represents A rs B N (D++U) (E++W) M K)
    (hn : ((B++(D++U))++J).Nodup) (he : (E++W).Nodup)
    (eq : (D++U).length = (E++W).length)
    (sep : ∀ j ∈ N++(E++W), j ∉ (B++(D++U))++J)
    (real : B'++N' ⊆ B++N)
    (hp : Product ((B++(D++U))++J) ((B'++(D++T))++W) (N'++(E++J)) M G)
    (he' : (E++J).Nodup) (eq' : (D++T).length = (E++J).length)
    (hf : Free G (D++T) (E++J)) :
    ∃ L, Represents A rs B' N' (D++T) (E++J) G L :=
  reconstruct (transfer (chart rep (List.nodup_append.mp hn).1 he eq) hn sep real hp) he' eq' hf


theorem span_basis (old : Basis A rs B) (rep : Represents A rs B' N' D E M K)
    (real : B ⊆ B'++N') (nd : B'.Nodup) (eq : B'.length = rs.length) :
    Basis A rs B' := by
  let L := column B' (sch M K E)
  have cols : ∀ i ∈ rs, ∀ y ∈ B, mv A B' (fun x => L x y) i = A i y := by
    intro i hi y hy
    by_cases h : y ∈ B'
    · rw [←ParityCheck.pick B' (A i) y h nd]
      apply congr_lin
      intro x _
      simp only [L,column,if_pos h]
      grind
    · have hn' := (List.mem_append.mp (real hy)).resolve_left h
      simpa only [L,column,if_neg h] using rep.real i hi y hn'
  have law (v : V → F) (i : R) (hi : i ∈ rs) :
      mv A B' (mv L B v) i = mv A B v i := by
    rw [←mv_comp]
    apply congr_lin
    intro y hy
    exact congrArg (fun z => z * v y) (cols i hi y hy)
  have free : Free L B' B := by
    intro v hv
    apply old.2.2 v
    intro i hi
    rw [←law v i hi]
    apply zero_lin
    intro x hx
    have e : mv L B v x = 0 := hv _ hx
    rw [e]
    grind
  refine ⟨eq,nd,?_⟩
  intro v hv
  obtain ⟨b,hb⟩ := free_solve L B' B old.2.1 (eq.trans old.1.symm) free v
  have zero : ∀ y ∈ B, b y = 0 := by
    apply old.2.2 b
    intro i hi
    rw [←law b i hi,←hv i hi]
    exact mv_congr _ _ _ (fun x hx => hb x hx)
  intro x hx
  rw [←hb x hx]
  apply zero_lin
  intro y hy
  rw [zero y hy]
  grind

theorem augment_basis (old : Basis A rs B) (rep : Represents A rs B N (D++U) (E++W) M K)
    (hn : ((B++(D++U))++J).Nodup) (he : (E++W).Nodup)
    (eq : (D++U).length = (E++W).length)
    (sep : ∀ j ∈ N++(E++W), j ∉ (B++(D++U))++J)
    (real : (B'++N').Perm (B++N)) (nd : B'.Nodup) (size : B'.length = rs.length)
    (hp : Product ((B++(D++U))++J) ((B'++(D++T))++W) (N'++(E++J)) M G)
    (he' : (E++J).Nodup) (eq' : (D++T).length = (E++J).length)
    (hf : Free G (D++T) (E++J)) :
    Basis A rs B' ∧ ∃ L, Represents A rs B' N' (D++T) (E++J) G L := by
  obtain ⟨L,rep'⟩ := augment rep hn he eq sep (fun _ h => real.mem_iff.mp h) hp he' eq' hf
  exact ⟨span_basis old rep' (fun _ h => real.mem_iff.mpr (List.mem_append.mpr (.inl h))) nd size,
    L,rep'⟩


/-- A postorder elimination of the surviving normal blossoms. The innermost
tip has no other incident dummy edge. The opposite axis need not be sparse. -/
inductive Peel (M : V → V → F) : List V → List V → Prop where
  | empty : Peel M [] []
  | pop {D E : List V} {t d : V} (pivot : M t d ≠ 0)
      (privateTip : (∀ e ∈ E, M t e = 0) ∨ (∀ x ∈ D, M x d = 0))
      (after : Peel M D E) : Peel M (t::D) (d::E)
  | reorder {D E D' E' : List V} (h : Peel M D E) (hd : D.Perm D') (he : E.Perm E') :
      Peel M D' E'

omit [DecidableEq V] in
theorem peel (p : Peel M D E) : D.length = E.length ∧ Free M D E := by
  induction p with
  | empty =>
    exact ⟨rfl,fun _ _ _ he => False.elim (List.not_mem_nil he)⟩
  | @pop D E t d hp side _ ih =>
    refine ⟨congrArg Nat.succ ih.1,ParityInsert.enlarge_free hp ?_⟩
    intro v hv
    apply ih.2
    intro x hx
    have h : dot (ParityBud.schur M t d) E v x = dot M E v x := by
      apply congr_lin
      intro e he
      rw [ParityBud.schur,Field.div_eq_mul_inv]
      rcases side with hl|hr
      · rw [hl e he]; grind
      · rw [hr x hx]; grind
    exact h.symm.trans (hv x hx)
  | reorder _ hd he ih =>
    refine ⟨hd.length_eq.symm.trans (ih.1.trans he.length_eq),?_⟩
    intro v hv e hm
    apply ih.2 v _ e (he.mem_iff.mpr hm)
    intro x hx
    exact (lin_perm (fun e => M x e*v e) he).trans (hv x (hd.mem_iff.mp hx))

theorem preserved (old : Basis A rs B) (rep : Represents A rs B N (D++U) (E++W) M K)
    (hn : ((B++(D++U))++J).Nodup) (he : (E++W).Nodup)
    (eq : (D++U).length = (E++W).length)
    (sep : ∀ j ∈ N++(E++W), j ∉ (B++(D++U))++J)
    (real : (B'++N').Perm (B++N)) (nd : B'.Nodup) (size : B'.length = rs.length)
    (hp : Product ((B++(D++U))++J) ((B'++(D++T))++W) (N'++(E++J)) M G)
    (he' : (E++J).Nodup) (post : Peel G (D++T) (E++J)) :
    Basis A rs B' ∧ ∃ L, Represents A rs B' N' (D++T) (E++J) G L :=
  augment_basis old rep hn he eq sep real nd size hp he' (peel post).1 (peel post).2


/-- The entire new row chart is invertible exactly where it is needed:
common columns are unit vectors, exchanged columns use the pivot minor. -/
theorem chart_free {X Y H L Z : List V} (xs : X.Perm (H++L)) (ys : Y.Perm (H++Z))
    (nd : X.Nodup) (fresh : ∀ z ∈ Z, z ∉ X) (reg : Free M L Z) :
    Free (column X M) X Y := by
  have nd' := List.nodup_append.mp (xs.nodup_iff.mp nd)
  have old : ∀ j ∈ H, j ∈ X := fun j hj => xs.mem_iff.mpr (List.mem_append.mpr (.inl hj))
  intro v hv
  have split (i : V) (hi : i ∈ X) :
      lin H (fun j => (if i=j then (1:F) else 0)*v j) + mv M Z v i = 0 := by
    have eq : lin (H++Z) (fun j => column X M i j * v j) = 0 :=
      (lin_perm _ ys).symm.trans (hv i hi)
    rw [lin_append] at eq
    refine Eq.trans ?_ eq
    congr 1
    · apply congr_lin
      intro j hj
      simp only [column,if_pos (old j hj)]
      grind
    · apply congr_lin
      intro j hj
      rw [column,if_neg (fresh j hj)]
  have zero : ∀ z ∈ Z, v z = 0 := by
    apply reg
    intro i hi
    have eq := split i (xs.mem_iff.mpr (List.mem_append.mpr (.inr hi)))
    rw [zero_lin H _ (by
      intro j hj
      have ne : i ≠ j := fun e => nd'.2.2 j hj i hi e.symm
      rw [if_neg ne]
      grind)] at eq
    change mv M Z v i = 0
    grind
  intro j hj
  rcases List.mem_append.mp (ys.mem_iff.mp hj) with h|h
  · have eq := split j (old j h)
    have he : mv M Z v j = 0 := by
      apply zero_lin
      intro z hz
      rw [zero z hz]
      grind
    rw [ParityCheck.pick H v j h nd'.1,he] at eq
    grind
  · exact zero _ h

theorem pivot_exists {X Y H L Z : List V} (xs : X.Perm (H++L)) (ys : Y.Perm (H++Z))
    (nd : X.Nodup) (ny : Y.Nodup) (size : L.length = Z.length)
    (fresh : ∀ z ∈ Z, z ∉ X) (reg : Free M L Z) :
    ∃ G, ∀ S, Product X Y S M G := by
  have eq : X.length = Y.length := by rw [xs.length_eq,ys.length_eq,List.length_append,List.length_append,size]
  have sol := fun y => free_solve (column X M) X Y ny eq
    (chart_free xs ys nd fresh reg) (fun i => column X M i y)
  refine ⟨fun z y => Classical.choose (sol y) z,?_⟩
  intro S i hi j _
  exact (Classical.choose_spec (sol j) i hi).symm

#print axioms through
#print axioms transpose_free
#print axioms eliminate
#print axioms chart
#print axioms reconstruct
#print axioms relation
#print axioms coord
#print axioms transfer
#print axioms augment
#print axioms span_basis
#print axioms augment_basis
#print axioms peel
#print axioms preserved
#print axioms chart_free
#print axioms pivot_exists
end ParityInsertAug
