import ParityPeelSlice

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
# Two passes of normalized row and column operations on dummy pairs

The marked side is the interior for a row tip and the exterior for a
column tip. Thus every pair has a marked row and an unmarked column.
-/
namespace ParityPeelPass
open Lean.Grind ParityBridge ParityRank ParityInsertFlow
variable {V R F : Type} [Field F]
  {M K : V → V → F} {D E B N : List V} {A : R → V → F} {rs : List R}

structure Gate (V : Type) where
  row : V
  col : V
  tipRow : Bool
  mark : V → Bool
  mr : mark row = true
  mc : mark col = false

variable (p : Gate V)
def inside (x : V) := p.mark x = p.tipRow
def hull (x : V) := inside p x ∨ x = p.row ∨ x = p.col
def Pivot (M : V → V → F) (p : Gate V) := M p.row p.col ≠ 0
def ROk (M : V → V → F) (p : Gate V) :=
  ∀ y, p.mark y = false → y ≠ p.col → M p.row y = 0
def COk (M : V → V → F) (p : Gate V) :=
  ∀ x, p.mark x = true → x ≠ p.row → M x p.col = 0
def Secure (M : V → V → F) (p : Gate V) :=
  Pivot M p ∧ (if p.tipRow then ROk M p else COk M p)
def Full (M : V → V → F) (p : Gate V) :=
  Pivot M p ∧ ROk M p ∧ COk M p

/-- A pair occurs before a strict ancestor or a disjoint pair.
The two hulls need not be materialized by the implementation. -/
structure Before (p q : Gate V) : Prop where
  row : q.row ≠ p.row
  col : q.col ≠ p.col
  outR : ¬inside p q.row
  outC : ¬inside p q.col
  same : ∀ x y, hull p x → hull p y → q.mark x = q.mark y

variable [DecidableEq V] (M : V → V → F)
def useR (p : Gate V) (i : V) := p.mark i = true ∧ i ≠ p.row
def useC (p : Gate V) (j : V) := p.mark j = false ∧ j ≠ p.col

instance useRd (p : Gate V) (i : V) : Decidable (useR p i) := by unfold useR; infer_instance
instance useCd (p : Gate V) (j : V) : Decidable (useC p j) := by unfold useC; infer_instance

def coeffR (p : Gate V) (i : V) := if useR p i then M i p.col / M p.row p.col else 0
def coeffC (p : Gate V) (j : V) := if useC p j then M p.row j / M p.row p.col else 0
def fix (p : Gate V) :=
  cols (rows M p.row (coeffR M p)) p.col (coeffC M p)

theorem row_zero : coeffR M p p.row = 0 := if_neg fun a => a.2 rfl
theorem col_zero : coeffC M p p.col = 0 := if_neg fun a => a.2 rfl

variable {M p}

theorem value_fix (hp : Pivot M p) (x y : V) :
    fix M p x y = if useR p x ∨ useC p y then
      M x y - M x p.col * M p.row y / M p.row p.col else M x y := by
  have := Field.mul_inv_cancel hp
  unfold fix rows cols coeffR coeffC
  by_cases a : useR p x <;> by_cases b : useC p y <;>
    simp only [a,b,Field.div_eq_mul_inv,↓reduceIte] <;> grind

theorem complete (hp : Pivot M p) : Full (fix M p) p := by
  have h := Field.mul_inv_cancel hp
  unfold Full Pivot ROk COk
  refine ⟨?_,?_,?_⟩
  · rw [value_fix hp,if_neg (by simp [useR,useC])]
    exact hp
  · intro y hy ne
    rw [value_fix hp,if_pos (.inr ⟨hy,ne⟩),Field.div_eq_mul_inv]
    grind
  · intro x hx ne
    rw [value_fix hp,if_pos (.inl ⟨hx,ne⟩),Field.div_eq_mul_inv]
    grind

theorem same (hp : Pivot M p) (x y : V)
    (z : M x p.col = 0 ∨ M p.row y = 0) : fix M p x y = M x y := by
  rw [value_fix hp]
  split
  · rw [Field.div_eq_mul_inv]; grind
  · rfl

variable {q : Gate V}

omit [DecidableEq V] in
theorem prior_tip (a : Before p q) (h : Secure M p) :
    if p.tipRow then M p.row q.col = 0 else M q.row p.col = 0 := by
  have h₁ := a.outR
  have h₂ := a.outC
  unfold inside at h₁ h₂
  have u := h.2
  split at u <;> split <;> first | contradiction | exact u _ (by grind) a.col | exact u _ (by grind) a.row

theorem keep_tip (a : Before p q) (h : Secure M p) (hq : Pivot M q) :
    Secure (fix M q) p := by
  have b := prior_tip a h
  have t := h.2
  unfold Secure Pivot
  cases e : p.tipRow
  · simp only [e,Bool.false_eq_true,↓reduceIte] at b t ⊢
    refine ⟨?_,?_⟩
    · rw [same hq _ _ (.inr b)]; exact h.1
    · intro i hi n
      rw [same hq _ _ (.inr b)]; exact t _ hi n
  · simp only [e,↓reduceIte] at b t ⊢
    refine ⟨?_,?_⟩
    · rw [same hq _ _ (.inl b)]; exact h.1
    · intro j hj n
      rw [same hq _ _ (.inl b)]; exact t _ hj n

theorem local_change (hp : Secure M p) {x y : V} (d : fix M p x y ≠ M x y) :
    hull p x ∧ hull p y := by
  have touched : useR p x ∨ useC p y := by
    apply Classical.byContradiction
    intro h
    exact d ((value_fix hp.1 x y).trans (if_neg h))
  have z₁ : M x p.col ≠ 0 := fun e => d (same hp.1 _ _ (.inl e))
  have z₂ : M p.row y ≠ 0 := fun e => d (same hp.1 _ _ (.inr e))
  have h := hp.2
  unfold hull inside
  unfold useR useC at touched
  cases e : p.tipRow
  · simp only [e,Bool.false_eq_true,↓reduceIte] at h
    unfold COk at h
    grind
  · simp only [e,↓reduceIte] at h
    unfold ROk at h
    grind

theorem across (a : Before p q) (hp : Secure M p) {x y : V}
    (hx : q.mark x = true) (hy : q.mark y = false) : fix M p x y = M x y := by
  apply Classical.byContradiction
  intro d
  obtain ⟨l,r⟩ := local_change hp d
  have h := a.same x y l r
  rw [hx,hy] at h; contradiction

theorem keep_full (a : Before p q) (hp : Secure M p) (h : Full M q) :
    Full (fix M p) q := by
  refine ⟨?_,?_,?_⟩
  · unfold Pivot
    rw [across a hp q.mr q.mc]
    exact h.1
  · intro y hy ne; rw [across a hp q.mr hy]; exact h.2.1 _ hy ne
  · intro x hx ne; rw [across a hp hx q.mc]; exact h.2.2 _ hx ne

theorem keeps_rep (rep : Represents A rs B N D E M K) (hd : p.row ∈ D) (he : p.col ∈ E)
    (nd : E.Nodup) : ∃ K', Represents A rs B N D E (fix M p) K' :=
  ⟨_,cols_ok (rows_ok rep hd (row_zero p M)) he nd (col_zero p M)⟩

variable {xs ys zs : List (Gate V)}

def Regular (M : V → V → F) (xs : List (Gate V)) :=
  Free M (xs.map Gate.row) (xs.map Gate.col)

omit [DecidableEq V] in
theorem columns (o : xs.Pairwise Before) : (xs.map Gate.col).Nodup := by
  apply List.pairwise_map.mpr
  exact o.imp (fun h => Ne.symm h.col)

/-- A dummy-only system is the zero-real-column instance of Represents. -/
theorem keeps_minor (reg : Regular M xs) (o : xs.Pairwise Before) (h : p ∈ xs) :
    Regular (fix M p) xs := by
  let zero : V → V → F := fun _ _ => 0
  have r : Represents zero [] [] [] (xs.map Gate.row) (xs.map Gate.col) M zero :=
    ⟨reg, by simp, by simp⟩
  obtain ⟨_,r'⟩ := keeps_rep (p:=p) r (List.mem_map_of_mem h) (List.mem_map_of_mem h) (columns o)
  exact r'.pivot

theorem shrink (o : (p::xs).Pairwise Before) (h : Secure M p)
    (r : Regular M (p::xs)) : Regular M xs := by
  have gone := ParityInsert.shrink_free h.1 (List.nodup_cons.mp (columns o)).1 r
  intro v hv j hj
  apply gone v _ j hj
  intro x hx
  have e : dot (ParityBud.schur M p.row p.col) (xs.map Gate.col) v x =
      dot M (xs.map Gate.col) v x := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    apply congr_lin
    intro y hy
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hy
    have z := prior_tip ((List.pairwise_cons.mp o).1 _ hw) h
    have t := prior_tip ((List.pairwise_cons.mp o).1 _ hu) h
    rw [ParityBud.schur,Field.div_eq_mul_inv]
    cases b : p.tipRow <;> simp [b] at z t <;> grind
  exact e.trans (hv x hx)

theorem next_nonzero (o : (xs++[p]).Pairwise Before) (r : Regular M (xs++[p]))
    (h : ∀ q ∈ xs, Secure M q) : Pivot M p := by
  induction xs with
  | nil => exact ParityPeelSlice.single r
  | cons q qs ih =>
    exact ih (List.pairwise_cons.mp o).2 (shrink o (h _ List.mem_cons_self) r)
      (fun s hs => h s (List.mem_cons_of_mem q hs))

def run (M : V → V → F) : List (Gate V) → V → V → F
  | [] => M
  | x::ws => run (fix M x) ws

def legal (M : V → V → F) : List (Gate V) → Prop
  | [] => True
  | x::ws => Pivot M x ∧ legal (fix M x) ws

theorem append (M : V → V → F) (xs ys : List (Gate V)) :
    run M (xs++ys) = run (run M xs) ys := by
  induction xs generalizing M with
  | nil => rfl
  | cons x xs ih => exact ih (fix M x)

theorem legal_append (l : legal M xs) (r : legal (run M xs) ys) :
    legal M (xs++ys) := by
  induction xs generalizing M with
  | nil => exact r
  | cons x xs ih => exact ⟨l.1,ih l.2 r⟩

theorem run_rep (rep : Represents A rs B N D E M K) (nd : E.Nodup)
    (h : ∀ p ∈ xs, p.row ∈ D ∧ p.col ∈ E) :
    ∃ K', Represents A rs B N D E (run M xs) K' := by
  induction xs generalizing M K with
  | nil => exact ⟨K,rep⟩
  | cons x xs ih =>
    obtain ⟨r,c⟩ := h x List.mem_cons_self
    obtain ⟨_,ok⟩ := keeps_rep (p:=x) rep r c nd
    exact ih ok (fun _ hi => h _ (List.mem_cons_of_mem _ hi))

theorem earlier (h : ∀ q ∈ xs, Before p q) (hp : Secure M p) (l : legal M xs) :
    Secure (run M xs) p := by
  induction xs generalizing M with
  | nil => exact hp
  | cons q qs ih =>
    exact ih (fun _ hi => h _ (List.mem_cons_of_mem q hi))
      (keep_tip (h q List.mem_cons_self) hp l.1) l.2

omit [DecidableEq V] in
theorem full_sec (h : Full M p) : Secure M p := by
  refine ⟨h.1,?_⟩
  split
  · exact h.2.1
  · exact h.2.2

def Prefixes (M : V → V → F) (done todo : List (Gate V)) :=
  ∀ u v, todo = u++v → Regular M (done++u)

theorem first (o : (xs++ys).Pairwise Before) (m : Prefixes M xs ys)
    (h : ∀ p ∈ xs, Secure M p) :
    legal M ys ∧ ∀ p ∈ xs++ys, Secure (run M ys) p := by
  induction ys generalizing M xs with
  | nil =>
    exact ⟨True.intro,fun p hp => h p (by simpa using hp)⟩
  | cons p ps ih =>
    have eq : xs++p::ps = (xs++[p])++ps := by simp
    rw [eq] at o ⊢
    have ord := (List.pairwise_append.mp o).1
    have hp := next_nonzero ord (m [p] ps rfl) h
    have set : ∀ q ∈ xs++[p], Secure (fix M p) q := by
      intro q hq
      rcases List.mem_append.mp hq with u|u
      · exact keep_tip ((List.pairwise_append.mp ord).2.2 q u p (by simp)) (h q u) hp
      · have e := List.mem_singleton.mp u
        rw [e]; exact full_sec (complete hp)
    have rest : Prefixes (fix M p) (xs++[p]) ps := by
      intro u v e
      have reg := m (p::u) v (by rw [e,List.cons_append])
      rw [List.append_assoc]
      rw [e,← List.append_assoc] at o
      have ord' := (List.pairwise_append.mp o).1
      rw [List.append_assoc] at ord'
      exact keeps_minor reg ord' (by simp)
    obtain ⟨l,s⟩ := ih o rest set
    exact ⟨⟨hp,l⟩,s⟩

theorem second (o : xs.Pairwise Before) (h : ∀ p ∈ xs, Secure M p) :
    legal M xs.reverse ∧ ∀ p ∈ xs, Full (run M xs.reverse) p := by
  induction xs with
  | nil => exact ⟨True.intro,by simp⟩
  | cons p ps ih =>
    obtain ⟨before,order⟩ := List.pairwise_cons.mp o
    obtain ⟨l,s⟩ := ih order (fun _ hq => h _ (List.mem_cons_of_mem _ hq))
    have hp := earlier (xs:=ps.reverse) (fun _ hq => before _ (List.mem_reverse.mp hq))
      (h p List.mem_cons_self) l
    rw [List.reverse_cons,append]
    refine ⟨legal_append l ⟨hp.1,True.intro⟩,?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact complete hp.1
    · exact keep_full (before q hq) hp (s q hq)

theorem restore (rep : Represents A rs B N D E M K) (nd : E.Nodup)
    (h : ∀ p ∈ xs, p.row ∈ D ∧ p.col ∈ E) (o : xs.Pairwise Before)
    (m : Prefixes M [] xs) :
    let out := run M (xs++xs.reverse)
    legal M (xs++xs.reverse) ∧
      (∀ p ∈ xs, Full out p) ∧ ∃ K', Represents A rs B N D E out K' := by
  intro out
  obtain ⟨l,s⟩ := first (xs:=[]) o m (by simp)
  obtain ⟨u,v⟩ := second o s
  refine ⟨legal_append l u,?_,run_rep rep nd ?_⟩
  · unfold out
    rw [append]; exact v
  · intro p hp
    exact h _ (by simpa using hp)

#print axioms row_zero
#print axioms col_zero
#print axioms value_fix
#print axioms complete
#print axioms same
#print axioms prior_tip
#print axioms keep_tip
#print axioms local_change
#print axioms across
#print axioms keep_full
#print axioms keeps_rep
#print axioms columns
#print axioms keeps_minor
#print axioms shrink
#print axioms next_nonzero
#print axioms append
#print axioms legal_append
#print axioms run_rep
#print axioms earlier
#print axioms full_sec
#print axioms first
#print axioms second
#print axioms restore
end ParityPeelPass
