import ParityPeelPass

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Protecting old tips across the augmentation and including untouched
pairs in the reverse pass. Inactive matrix positions are padded by zero. -/
namespace ParityPeelMixed
open Lean.Grind ParityBridge ParityRank ParityInsertAug ParityPeel ParityPeelPass
variable {V R F : Type} [Field F] [DecidableEq V] {M G K : V → V → F}
  {X Y S H L Z D E B N : List V} {A : R → V → F} {rs : List R}
  {xs ys : List (Gate V)} {p : Gate V}

def pad (Y S : List V) (G : V → V → F) (i j : V) :=
  if i ∈ Y ∧ j ∈ S then G i j else 0

theorem pad_rep (rep : Represents A rs B N D E G K) :
    Represents A rs B N D E (pad (B++D) (N++E) G) K :=
  ParityInsert.replace rep (fun _ hi _ hj => if_pos ⟨hi,hj⟩)

theorem pad_reg (h : Regular G xs)
    (onBoard : ∀ p ∈ xs, p.row ∈ Y ∧ p.col ∈ S) : Regular (pad Y S G) xs := by
  intro v hz
  apply h v
  intro x hx
  have eq : dot G (xs.map Gate.col) v x = dot (pad Y S G) (xs.map Gate.col) v x := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    apply congr_lin
    intro z he
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
    rw [pad,if_pos ⟨(onBoard _ hp).1,(onBoard _ hq).2⟩]
  exact eq.trans (hz x hx)

/-- A common row vanishing on all exchanged-in columns is just
the corresponding coordinate in the new chart. -/
theorem row_retained (hp : Product X Y S M G) (ny : Y.Nodup)
    {x : V} (hx : x ∈ X) (hy : x ∈ Y) (hz : ∀ y ∈ Y, y ∉ X → M x y = 0)
    {z : V} (hs : z ∈ S) : G x z = column X M x z := by
  rw [hp x hx z hs]
  rw [← ParityCheck.pick Y (fun y => G y z) x hy ny]
  apply congr_lin
  intro y h
  by_cases e : y ∈ X
  · simp only [column,if_pos e]
    grind
  · have ne : x ≠ y := fun t => e (t ▸ hx)
    rw [column,if_neg e,if_neg ne,hz y h e]

/-- A retained column supported on common rows gets no new entries
and keeps its entries there. -/
theorem col_retained (hp : Product X Y S M G) (ny : Y.Nodup)
    (reg : Free (column X M) X Y)
    {z : V} (hs : z ∈ S) (hz : z ∉ X) (vanish : ∀ i ∈ X, i ∉ Y → M i z = 0)
    {x : V} (hy : x ∈ Y) :
    G x z = if x ∈ X then M x z else 0 := by
  let b := fun i => if i ∈ X then M i z else 0
  have test (i : V) (hi : i ∈ X) :
      dot (column X M) Y b i = column X M i z := by
    have e : dot (column X M) Y b i =
        lin Y (fun y => (if i = y then (1:F) else 0)*b y) := by
      apply congr_lin
      intro y _
      by_cases t : y ∈ X
      · simp only [column,if_pos t]
        grind
      · have zero : b y = 0 := if_neg t
        rw [zero]; grind
    rw [e,column,if_neg hz]
    by_cases t : i ∈ Y
    · rw [ParityCheck.pick Y b i t ny]; exact if_pos hi
    · rw [vanish i hi t]
      apply zero_lin
      intro y h
      have ne : i ≠ y := fun w => t (w ▸ h)
      rw [if_neg ne]
      grind
  have key : ∀ i ∈ X, dot (column X M) Y (fun y => (1:F)*G y z - 1*b y) i = 0 := by
    intro i hi
    have e : dot (column X M) Y (fun y => G y z) i = column X M i z := (hp i hi z hs).symm
    rw [dot_sub,e,test i hi]; grind
  have t := reg _ key x hy
  change G x z = b x
  grind

variable {W : List V}

/-- The moved old rows and incoming columns are all exterior to the
untouched gate. This is an assumption only about label sets. -/
def Away (p : Gate V) (X Y : List V) :=
  (∀ i ∈ X, i ∉ Y → ¬inside p i) ∧ (∀ j ∈ Y, j ∉ X → ¬inside p j)

theorem secure_after (hp : Product X Y S M G) (ny : Y.Nodup)
    (reg : Free (column X M) X Y) (cut : W ⊆ Y)
    (hr : p.row ∈ X) (hw : p.row ∈ W)
    (hc : p.col ∉ X) (hc' : p.col ∉ Y) (hs : p.col ∈ S)
    (old : Secure M p) (away : Away p X Y) : Secure (pad W S G) p := by
  have hy := cut hw
  have h := old.2
  have nz := old.1
  unfold Secure Pivot
  cases e : p.tipRow
  · simp only [e,Bool.false_eq_true,↓reduceIte] at h ⊢
    have z : ∀ i ∈ X, i ∉ Y → M i p.col = 0 := by
      intro i hi he
      have u := away.1 i hi he
      unfold inside at u
      exact h i (by grind) (fun eq => he (eq ▸ hy))
    constructor
    · rw [pad,if_pos ⟨hw,hs⟩,col_retained hp ny reg hs hc z hy,if_pos hr]; exact nz
    · intro x hx n
      rw [pad]; split
      · rename_i t
        rw [col_retained hp ny reg hs hc z (cut t.1),h x hx n]
        split <;> rfl
      · rfl
  · simp only [e,↓reduceIte] at h ⊢
    have z : ∀ j ∈ Y, j ∉ X → M p.row j = 0 := by
      intro j hj he
      have u := away.2 j hj he
      unfold inside at u
      exact h j (by grind) (fun eq => hc' (eq ▸ hj))
    constructor
    · rw [pad,if_pos ⟨hw,hs⟩,row_retained hp ny hr hy z hs,column,if_neg hc]; exact nz
    · intro y hq n
      rw [pad]; split
      · rename_i t
        rw [row_retained hp ny hr hy z t.2,column]
        have ne : y ≠ p.row := fun eq => by rw [eq,p.mr] at hq; contradiction
        rw [if_neg ne,h y hq n]
        split <;> rfl
      · rfl

omit [DecidableEq V] in
theorem lift (o : (xs++ys).Pairwise Before) (h : ∀ p ∈ xs, Secure M p)
    (r : Regular M ys) : Regular M (xs++ys) := by
  induction xs with
  | nil => exact r
  | cons p xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp o
    have sec := h p List.mem_cons_self
    have last := ih rest (fun q hq => h q (List.mem_cons_of_mem _ hq))
    apply ParityPeel.attach last sec.1
    cases e : p.tipRow
    · right
      intro x hx
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
      have z := prior_tip (first q hq) sec
      simpa [e] using z
    · left
      intro y hy
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
      have z := prior_tip (first q hq) sec
      simpa [e] using z

omit [DecidableEq V] in
theorem lift_all (o : (xs++ys).Pairwise Before) (h : ∀ p ∈ xs, Secure M p)
    (r : Prefixes M [] ys) : Prefixes M xs ys := by
  intro u v d
  have reg : Regular M u := r u v d
  rw [d,←List.append_assoc] at o
  exact lift (List.pairwise_append.mp o).1 h reg

def program (xs ys : List (Gate V)) := ys ++ (xs++ys).reverse

theorem two_passes (rep : Represents A rs B N D E M K) (nd : E.Nodup)
    (board : ∀ p ∈ xs++ys, p.row ∈ D ∧ p.col ∈ E)
    (o : (xs++ys).Pairwise Before) (h : ∀ p ∈ xs, Secure M p)
    (r : Prefixes M [] ys) :
    let out := run M (program xs ys)
    legal M (program xs ys) ∧ (∀ p ∈ xs++ys, Full out p) ∧
      ∃ K', Represents A rs B N D E out K' := by
  intro out
  obtain ⟨a,b⟩ := first o (lift_all o h r) h
  obtain ⟨u,v⟩ := second o b
  refine ⟨legal_append a u,?_,run_rep rep nd ?_⟩
  · unfold out program
    rw [ParityPeelPass.append]; exact v
  · intro p hp
    apply board
    rcases List.mem_append.mp hp with h₁|h₂
    · exact List.mem_append.mpr (.inr h₁)
    · exact List.mem_reverse.mp h₂

variable {B' N' U W J T : List V}
  (s : Labels B N B' N' D E U W J T H L Z)

structure Data (M : V → V → F) (B B' D E U W J T : List V) (xs ys : List (Gate V)) : Prop where
  old : ∀ p ∈ xs, p.row ∈ D ∧ p.col ∈ E
  new : ∀ p ∈ ys, p.row ∈ T ∧ p.col ∈ J
  separate : ∀ e ∈ E, e ∉ (B'++(D++T))++W
  active : ∀ p ∈ xs, Secure M p
  outside : ∀ p ∈ xs, Away p ((B++(D++U))++J) ((B'++(D++T))++W)
  order : (xs++ys).Pairwise Before

def current (B' N' D E T J : List V) (G : V → V → F) :=
  pad (B'++(D++T)) (N'++(E++J)) G

include s in
theorem after (d : Data M B B' D E U W J T xs ys)
    (hp : Product ((B++(D++U))++J) ((B'++(D++T))++W) (N'++(E++J)) M G)
    (full : Free M ((L++U)++J) ((Z++W)++T))
    (rep : Represents A rs B' N' (D++T) (E++J) G K)
    (pref : Prefixes G [] ys) :
    let post := current B' N' D E T J G
    let out := run post (program xs ys)
    legal post (program xs ys) ∧ (∀ p ∈ xs++ys, Full out p) ∧
      ∃ K', Represents A rs B' N' (D++T) (E++J) out K' := by
  intro post out
  have chart := chart_free (split_before s) (split_after s) s.before (outside s) full
  refine two_passes (pad_rep rep) (List.nodup_append.mp s.alt).2.1 ?_ d.order ?_ ?_
  · intro p hp
    rcases List.mem_append.mp hp with g|g
    · obtain ⟨a,b⟩ := d.old p g
      exact ⟨List.mem_append.mpr (.inl a),List.mem_append.mpr (.inl b)⟩
    · obtain ⟨a,b⟩ := d.new p g
      exact ⟨List.mem_append.mpr (.inr a),List.mem_append.mpr (.inr b)⟩
  · intro p h
    obtain ⟨a,b⟩ := d.old p h
    have row : p.row ∈ (B++(D++U))++J := by simp [a]
    have now : p.row ∈ B'++(D++T) := by simp [a]
    have col : p.col ∉ (B++(D++U))++J := s.sep _ (by simp [b])
    exact secure_after hp s.after chart (fun _ hi => List.mem_append.mpr (.inl hi))
      row now col (d.separate _ b) (by simp [b]) (d.active p h) (d.outside p h)
  · intro u v e
    apply pad_reg (pref u v e)
    intro p h
    have t : p ∈ ys := by rw [e]; exact List.mem_append.mpr (.inl h)
    obtain ⟨a,b⟩ := d.new p t
    simp [a,b]

#print axioms pad_rep
#print axioms pad_reg
#print axioms row_retained
#print axioms col_retained
#print axioms secure_after
#print axioms lift
#print axioms lift_all
#print axioms two_passes
#print axioms after
end ParityPeelMixed
