import ParityInstall
import ParityPeelData

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! One algebraic augmentation from a pair of search arms.
All hypotheses on matrix entries precede the masked copies.
The reverse pass also visits the old surviving dummy pairs. -/
namespace ParityRestore
open Lean.Grind ParityBR ParityRank ParityBridge ParityPeelPass ParityPeelMixed
  ParityInsertAug ParityInstall ParityAugment ParityNonzero
variable {V F K P R : Type} [Field F] [DecidableEq V] {G : Graph V} {f : ParityPD.Frame V}
  {A : R → V → F} {rs : List R} {M K₀ : V → V → F}
  {Z H L D E B N B' N' U W J T : List V} {m : V → V} {support : V → V → Prop}
  {p q : Gate V} {a : Tags V} {xs ys : List (Gate V)}

theorem one (h : Secure M p) (r : p.row ≠ q.col) (t : p.col ≠ q.row)
    (x : a.src q.row ≠ p.row) (y : m (a.src q.row) ≠ p.col)
    (i : ¬ParityPeelPass.inside p (a.src q.row)) (j : ¬ParityPeelPass.inside p (m (a.src q.row))) :
    Secure (write a m M q) p := by
  refine ⟨?_,?_⟩
  · unfold Pivot
    rw [write,if_neg r,if_neg t]
    exact h.1
  have z := h.2
  unfold ParityPeelPass.inside at i j
  cases side : p.tipRow
  · simp only [side,Bool.false_eq_true,↓reduceIte] at z ⊢
    intro k hk ne
    rw [write,if_neg t]
    split
    · rw [z _ (by grind) x]; simp
    · exact z _ hk ne
  · simp only [side,↓reduceIte] at z ⊢
    intro k hk ne
    rw [write,if_neg r]
    split
    · rw [z _ (by grind) y]; simp
    · exact z _ hk ne

variable (s : ParityPeel.Labels B N B' N' D E U W (ys.map Gate.col) (ys.map Gate.row) H L Z)
  (d : Data M B B' D E U W (ys.map Gate.col) (ys.map Gate.row) xs ys)
  (o : Only M (L++U) (Z++W) m) (sch : Schedule (L++U) (Z++W) m a ys)

include s in
omit [DecidableEq V] in
theorem new_label {i : V} (hi : i ∈ B++(D++U)) (hq : q ∈ ys) : i ≠ q.col :=
  (List.nodup_append.mp s.before).2.2 i hi _ (List.mem_map.mpr ⟨q,hq,rfl⟩)

include s d o sch in
theorem copied : Data (build a m M ys) B B' D E U W (ys.map Gate.col) (ys.map Gate.row) xs ys := by
  refine ⟨d.old,d.new,d.separate,?_,d.outside,d.order⟩
  intro p hp
  obtain ⟨r,t⟩ := d.old _ hp
  obtain ⟨left,right⟩ := d.outside _ hp
  have each {M' : V → V → F} (h : Secure M' p) (q : Gate V) (hq : q ∈ ys) :
      Secure (write a m M' q) p := by
    obtain ⟨ra,rb⟩ := (ParityPeelData.exchanged s).1 _ (sch.fromRow _ hq)
    obtain ⟨ca,cb⟩ := (ParityPeelData.exchanged s).2 _ (o.1.row _ (sch.fromRow _ hq)).1
    refine one h (new_label s (by simp [r]) hq) ?_ ?_ ?_ (left _ ra rb) (right _ ca cb)
    · intro eq
      apply d.separate _ t
      rw [eq]; have := (d.new _ hq).1; simp [this]
    · intro eq
      apply rb
      rw [eq]; simp [r]
    · intro eq
      exact d.separate _ t (eq ▸ ca)
  have all (zs : List (Gate V)) (sub : zs ⊆ ys) (M' : V → V → F) (h : Secure M' p) :
      Secure (build a m M' zs) p := by
    induction zs generalizing M' with
    | nil => exact h
    | cons q zs ih =>
      exact ih (fun _ u => sub (List.mem_cons_of_mem _ u)) _ (each h q (sub List.mem_cons_self))
  exact all ys (fun _ h => h) M (d.active p hp)

include s in
theorem kept (fresh : ∀ p ∈ ys, p.row ∉ N++(E++W))
    (rep : Represents A rs B N (D++U) (E++W) M K₀) :
    Represents A rs B N (D++U) (E++W) (build a m M ys) K₀ :=
  ParityInsert.replace rep (fun i hi j hj => keep a m M i j (fun _ h => new_label s hi h)
    (fun p hp ne => fresh p hp (ne ▸ hj)))


def Success (A : R → V → F) (rs : List R) (B B' N' D E U W L Z : List V)
    (M : V → V → F) (row : V → V) (xs ys : List (Gate V)) : Prop :=
  let T := ys.map Gate.row
  let J := ys.map Gate.col
  Free M ((L++U)++J) ((Z++W)++T) ∧ Basis A rs B' ∧
  ∃ G, (∀ S, Product ((B++(D++U))++J) ((B'++(D++T))++W) S M G) ∧
    (∃ K', Represents A rs B' N' (D++T) (E++J) G K') ∧
    (∀ S Q, T.Perm (Q++S) → Free G S (S.map row)) ∧
    let post := current B' N' D E T J G
    let out := run post (program xs ys)
    legal post (program xs ys) ∧ (∀ p ∈ xs++ys, Full out p) ∧
      ∃ K', Represents A rs B' N' (D++T) (E++J) out K'

variable (fresh : ∀ p ∈ ys, p.row ∉ N++(E++W))
    (rows : (xs.map Gate.row).Perm D) (cols : (xs.map Gate.col).Perm E)
    (old : Basis A rs B) (rep : Represents A rs B N (D++U) (E++W) M K₀)

include s d fresh rows cols old rep
include o sch in
theorem apply_copies :
    Success A rs B B' N' D E U W L Z (build a m M ys) a.row xs ys := by
  let c := copies sch o.1
  have oo := transfer (ParityInstall.same sch M) o
  have row : (ys.map Gate.col).Perm ((ys.map Gate.row).map c.row) := by
    rw [List.map_map]
    exact List.Perm.of_eq (List.map_congr_left (fun p hp => (sch.key p hp).symm))
  have dd := copied s d o sch
  have ghost := ParityPeelData.ghost s dd rows cols
  obtain ⟨G₁,prod,basis,⟨K₁,repr⟩,sub⟩ := step3 s oo c row old (kept s fresh rep) ghost
  have dc := (List.nodup_append.mp (disjoint s)).2.1
  have full := (ParityConcurrent.every c (basic s) oo _ (fun _ h => h) dc row).2
  have pref := ParityAugment.prefixes s oo c row (prod _) ys (.refl _) sch.key
  exact ⟨full,basis,G₁,prod,⟨K₁,repr⟩,sub,ParityPeelMixed.after s dd (prod _) full repr pref⟩

theorem route [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P]
    [Std.LawfulOrderLT P] [OrderedAdd P]
    (r : Route G f (L++U) (Z++W)) (dual : ParityTight.Dual G support K P)
    (e : Realizes support M (L++U) (Z++W)) :
    ∃ m, Match G (fun i => i ∈ (L++U)++(Z++W)) m ∧ Only M (L++U) (Z++W) m ∧
      ∀ a, Schedule (L++U) (Z++W) m a ys →
        Success A rs B B' N' D E U W L Z (build a m M ys) a.row xs ys := by
  obtain ⟨m,mat,oo⟩ := forced dual e (basic s) (path r (basic s))
  exact ⟨m,mat,oo,fun _ h => apply_copies s d oo h fresh rows cols old rep⟩

#print axioms one
#print axioms new_label
#print axioms copied
#print axioms kept
#print axioms apply_copies
#print axioms route
end ParityRestore
